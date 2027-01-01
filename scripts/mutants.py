#!/usr/bin/env python3
"""Breaks the checks of `ae justify second` in thousands of small ways, one at a time, and lists the breaks that no check notices.

    python3 scripts/mutants.py WORKDIR [JOBS [NAMES]]

WORKDIR is a new directory outside the repository, where an instrumented copy is built (nothing in the repository is changed). The breaks: a condition
turned round, a conjunction made false, a disjunction made true, a count turned round. All are built in at once and switched on by number, so a run
takes some five minutes. What is listed isn't always a gap: loosening an assertion that holds is never noticed, and those are only counted.
docs/tests.md says what was found. NAMES, function names with commas between them, breaks only these, say after a gap in them was closed. (A break in one check only is charged to the checks that call it, and then to all of them.)
"""
import collections, glob, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.abspath(sys.argv[1]); JOBS = int(sys.argv[2]) if len(sys.argv) > 2 else max(1, (os.cpu_count() or 4) - 3)
ONLY = set(sys.argv[3].split(',')) if len(sys.argv) > 3 else None
if os.path.commonpath([ROOT, WORK]) == ROOT or os.path.exists(WORK): sys.exit('WORKDIR has to be new, and outside the repository')
shutil.copytree(ROOT + '/rust/justify/src', WORK + '/src'); os.chdir(WORK)
if os.path.exists(ROOT + '/rust/Cargo.lock'): shutil.copy(ROOT + '/rust/Cargo.lock', 'Cargo.lock')
open('Cargo.toml', 'w').write('''[workspace]
[package]
name = "ae-justify"
version = "0.1.0"
edition = "2021"
[dependencies]
ae-records = { path = "RECORDS" }
rayon = "1"
rustc-hash = "2"
[profile.release]
opt-level = 2
debug = false
codegen-units = 16
overflow-checks = false
'''.replace('RECORDS', ROOT + '/rust/records'))

# 1. the copy, with every break switchable
base='src/second/'
muts=[]; checks=[]
def skip(s): return 'AE_SHOW' in s or 'println!' in s
for f in sorted(glob.glob(base+'*.rs')):
    fn=None; out=[]
    for no,l in enumerate(open(f).read().split('\n'),1):
        m=re.match(r'(?:pub(?:\(super\))? )?fn (\w+)',l)
        if m: fn=m[1]
        s=l.strip()
        if fn is None or f.endswith('mod.rs') or s.startswith('//') or skip(l) or 'const ' in l or 'let-else' in l or '"' in re.sub(r'fail\(.*','',l) and 'say' not in l and 'fail' not in l:
            out.append(l); continue
        code,cm=(l.split(' // ',1)+[None])[:2]
        def new(kind):
            muts.append(dict(id=len(muts)+1,file=f,line=no,fn=fn,kind=kind,src=s[:200])); return len(muts)
        # negated ifs
        def neg(m):
            c=m[2]
            if 'let ' in c or c.count('(')!=c.count(')') or c.count('{')!=c.count('}') or c.count('[')!=c.count(']'): return m[0]
            return '%sif (%s) == crate::mt(%d) {'%(m[1],c,new('negated condition'))
        if not re.search(r'=>|\|\w*\| if',code): code=re.sub(r'^(\s*(?:\} else )?)if (.+?) \{(?=\s*$|.*\}\s*;?$)',neg,code)
        def u(m):
            i=m.end(); d=1; j=i
            return m[0]
        # u32::from( cond ) negated
        k=0
        while True:
            i=code.find('u32::from(',k)
            if i<0: break
            j=i+10; d=1
            while j<len(code) and d: d+={'(':1,')':-1}.get(code[j],0); j+=1
            if d or not re.search(r'[+]= *$|[+]=.*$',code[:i]): k=i+10; continue
            c=code[i+10:j-1]; r='u32::from((%s) == crate::mt(%d))'%(c,new('negated count'))
            code=code[:i]+r+code[j:]; k=i+len(r)
        if 'if let' not in code and 'while let' not in code and 'matches!' not in code:
            code=re.sub(r' && ',lambda m:' && crate::mt(%d) && '%new('conjunction made false'),code)
            code=re.sub(r'(?<=[\w)\]]) \|\| (?=[\w(!])',lambda m:' || crate::mk(%d) || '%new('disjunction made true'),code)
        out.append(code+(' // '+cm if cm else ''))
    open(f,'w').write('\n'.join(out))
t=open(base+'mod.rs').read()
t=t.replace('pub fn report() -> String {','pub fn run_one(i: usize) -> Option<(String, String)> {\n    let checks = all_checks();\n    checks.get(i).map(|c| (c.0.to_string() + " " + c.1, format!("{:?}", c.2())))\n}\npub fn all_checks() -> Vec<(&\'static str, &\'static str, fn() -> Check)> {',1)
i=t.index('let checks: [('); i0=t.rindex('\n',0,t.rindex('let mut out',0,i)); j=t.index('    ];\n    for (what',i)
body=t[t.index('= [',i)+2:j]
t=t[:i0]+'\n    let checks: Vec<(&\'static str, &\'static str, fn() -> Check)> = vec!'+body.lstrip()+'    ];\n    checks\n}\n'
open(base+'mod.rs','w').write(t)
if ONLY is not None:
    if ONLY - {m['fn'] for m in muts}: sys.exit('nothing to break in ' + ', '.join(ONLY - {m['fn'] for m in muts}))
    muts = [m for m in muts if m['fn'] in ONLY]
names=re.findall(r'^\s*\("(.*?)", "(.*?)", (?:\w+::)?(\w+)\),',body,re.M)
assert len(names)==len(re.findall(r'^\s*\("',body,re.M)),'a check in mod.rs that this script misses would shift all after it' 
json.dump(dict(muts=muts,checks=names),open('muts.json','w'))
p='src/lib.rs'; t=open(p).read()
t+='''
pub static MUT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
#[inline] pub fn mt(i: u32) -> bool { MUT.load(std::sync::atomic::Ordering::Relaxed) != i }
#[inline] pub fn mk(i: u32) -> bool { !mt(i) }
'''
open(p,'w').write(t)
open('src/main.rs','w').write('''fn main() {
    let a: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    ae_justify::MUT.store(a[1] as u32, std::sync::atomic::Ordering::Relaxed);
    match ae_justify::second::run_one(a[0]) { Some((n, r)) => println!("{n}\\t{r}"), None => std::process::exit(9) }
}
''')
print(len(muts), 'breaks in', len(names), 'checks')

t = open(base + 'mod.rs').read() + '\npub fn report() -> String { String::new() }\n'; open(base + 'mod.rs', 'w').write(t)
for f in glob.glob(base + '*.rs'):
    s = open(f).read(); open(f, 'w').write(re.sub(r'include_str!\("[./]*docs/', 'include_str!("' + ROOT + '/docs/', s))
env = dict(os.environ, CARGO_TARGET_DIR=WORK + '/target')
subprocess.run(['cargo', 'build', '--release', '--quiet'], check=True, env=env)

# 2. each break against the checks that reach it, and those that are left against all
D = dict(muts=muts, checks=names)
src='\n'.join(open(f).read() for f in glob.glob('src/second/*.rs') if not f.endswith('mod.rs'))
body={}; cur=None
for l in src.split('\n'):
    m=re.match(r'(?:pub(?:\(super\))? )?fn (\w+)',l)
    if m: cur=m[1]; body[cur]=''
    if cur: body[cur]+=l+'\n'
call={f:{w for w in re.findall(r'(?<![.\w])(\w+)\b(?=\(|\)|,)',b) if w in body and w!=f} for f,b in body.items()}
def reach(f):
    seen={f}; st=[f]
    while st:
        for g in call.get(st.pop(),()):
            if g not in seen: seen.add(g); st.append(g)
    return seen
B='target/release/ae-justify'
idx={c[2]:i for i,c in enumerate(D['checks'])}
rc={f:reach(f) for f in idx}
def run(i,m,to):
    try: r=subprocess.run([B,str(i),str(m)],capture_output=True,text=True,timeout=to); return r.stdout if r.returncode==0 else 'crash'
    except subprocess.TimeoutExpired: return 'timeout'
base={}; tm={}
for f,i in idx.items():
    t=time.time(); base[f]=run(i,0,120); tm[f]=time.time()-t
bad=[f for f in base if 'Ok(' not in base[f]]; print('baseline not ok',bad,'total s',round(sum(tm.values()),1),'slowest',sorted(tm.items(),key=lambda x:-x[1])[:8],flush=True)
def job(m):
    fs=sorted((f for f in idx if m['fn'] in rc[f]),key=lambda f:(f!=m['fn'],m['fn'] not in call[f],tm[f]))
    if not fs: return m['id'],'nocheck'
    for f in fs:
        if run(idx[f],m['id'],max(3,tm[f]*8))!=base[f]: return m['id'],'killed'
    return m['id'],'survived'
with ThreadPoolExecutor(JOBS) as ex: res=dict(ex.map(job,D['muts']))

ORIG = {}
def lines(m):
    L = ORIG.setdefault(m['file'], open(ROOT + '/rust/justify/' + m['file']).read().split('\n')); n = m['line'] - 1
    return ' '.join(L[n:n + 2])
left = [m for m in muts if res[m['id']] in ('survived', 'nocheck')]
loose = [m for m in left if 'fail(' in lines(m) and m['kind'] != 'negated condition']
def everywhere(m):
    return m, not any(run(idx[f], m['id'], max(3, tm[f] * 8)) != base[f] for f in idx)
with ThreadPoolExecutor(JOBS) as ex: rest = [m for m, s in ex.map(everywhere, [m for m in left if m not in loose]) if s]
dead = [m for m in rest if 'fail(' in lines(m)]
print(f"noticed {len(muts) - len(loose) - len(rest)}, assertions loosened {len(loose)}, not noticed {len(rest)}, of these assertions that nothing reaches {len(dead)}")
for m in rest: print(f"  {m['fn']} {m['file'][11:]}:{m['line']} {m['kind']} | {m['src'][:150]}")
