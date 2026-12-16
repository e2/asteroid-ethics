//! Reports and the golden files that pin them (tests/golden/).
//!
//! A golden engine file starts with the command line that makes it, e.g.
//! `# report --nf 3 --classes 1 --ablations 2`; the rest is that command's output.

use crate::ctx::Ctx;
use crate::params::{Params, RULES};
use crate::search::report;

/// The full kernel and, with `ablations`, each rule switched off in turn.
pub fn kernel_report(p: Params, h: usize, ablations: bool) -> String {
    let mut out = report(&Ctx::new(p), h, "full kernel");
    if ablations {
        for r in RULES.iter().filter(|r| p.rules.has(**r)) {
            out += &report(&Ctx::new(Params { rules: p.rules.without(*r), ..p }), h, &format!("without {} ({})", r.name(), r.text()));
        }
    }
    out
}

/// The output of `ae report ARGS`: scenario options, `--ablations`, and the horizon last.
pub fn report_from_args(args: &[String]) -> String {
    let (p, rest) = Params::parse(args);
    let ablations = rest.iter().any(|a| a == "--ablations");
    let h: usize = rest.iter().filter(|a| *a != "--ablations").last().map_or(2, |s| s.parse().expect("horizon"));
    kernel_report(p, h, ablations)
}

/// The golden engine files: (name, arguments of `ae report`).
pub const JOBS: [(&str, &str); 31] = [
    ("nf2_c2_h1", "--ablations 1"),
    ("nf2_c2_h2", "--ablations 2"),
    ("nf2_c2_h3", "--ablations 3"),
    ("nf2_c1_h3", "--classes 1 --ablations 3"),
    ("nf3_c1_j1_h2", "--nf 3 --classes 1 --j3 1 --ablations 2"),
    ("nf3_c1_h2", "--nf 3 --classes 1 --ablations 2"),
    ("nf3_c2_h2", "--nf 3 2"),
    ("nd2_nf2_c1_h1", "--nd 2 --classes 1 --ablations 1"),
    ("nd2_nf3_c1_h1", "--nd 2 --nf 3 --classes 1 1"),
    ("nd2_nf2_c1_h2", "--nd 2 --classes 1 2"),
    ("prepared_h2", "--prepared on --ablations 2"),
    ("prepared_h3", "--prepared on 3"),
    ("slips1_h2", "--slips 1 --ablations 2"),
    ("slips1_prepared_h2", "--slips 1 --prepared on 2"),
    ("late_h2", "--late on --ablations 2"),
    ("violent_h2", "--record violent --ablations 2"),
    ("private_h2", "--record private --ablations 2"),
    ("pledge1_h2", "--pledge 1 --ablations 2"),
    ("j1_h2", "--j3 1 --ablations 2"),
    ("nl1_c1_h2", "--nl 1 --classes 1 --ablations 2"),
    ("choice_h2", "--defence choice --ablations 2"),
    ("hired_c1_h2", "--defence hired --classes 1 --ablations 2"),
    ("nl1_choice_c1_h2", "--nl 1 --defence choice --classes 1 2"),
    ("violent_ostracism_h2", "--record violent --ostracism on --ablations 2"),
    ("private_ostracism_h2", "--record private --ostracism on 2"),
    ("late_admission_h2", "--late on --admission on --ablations 2"),
    ("surcharge_h2", "--surcharge on --ablations 2"),
    ("disguise_speech_h2", "--disguise speech 2"),
    ("disguise_author_h2", "--disguise author --ablations 2"),
    ("disguise_staged_h2", "--disguise author --staged on 2"),
    ("nowills_nd2_c1_h1", "--wills off --nd 2 --classes 1 1"),
];

/// The text of one golden engine file.
pub fn golden(args: &str) -> String {
    let v: Vec<String> = args.split_whitespace().map(String::from).collect();
    format!("# report {args}\n{}", report_from_args(&v))
}
