//! ae: command line. Scenario options (all commands): --nf N --nd N --nl N --classes C --j3 J
//! --without RULE (A8 K2 K7 J3) --record possession|violent|private --prepared on|off --late on|off
//! --slips N --pledge N --drone M --drones N --custody begun|future|custodial --commission on|off --fiduciary on|off --custodians owner|anyone --transfer on|off --price on|off --defence all|choice|hired --surcharge on|off --disguise off|speech|author --staged on|off --preempt off|first|always|armed --burdens off|instrument|contact --spread on|off --consequence on|off --strength N --wills on|off --ostracism on|off
//! --admission on|off
//!
//!   ae report  [options] [--ablations] H    every outcome with its count; --ablations adds each rule off
//!   ae reach   [options] [--maxd D]         the states reachable in any number of rounds (closure)
//!   ae example [options] H TEXT             one scenario whose conclusion contains TEXT
//!   ae table   [options] H                  TSV: parameters, outcome, failure atoms, count
//!   ae variation NAME                       world, mistakes, coalition, defence, evidence, authority, coverage, deterrable, revision, dominance, conventions, mixed, drones, fleets
//!   ae sample  [options] [--h H --stories N --seed S --replay K]   sampled stories (kernel.md §9.17)
//!   ae sim     [--scenes | --scene NAME]    one run, animated; a scene shows one part of the engine
//!   ae colony  [--seed N --log FILE --replay FILE --survey N]   a small roguelike world of robots, drones and goods
//!   ae evidence NF ND H                     the rules of proof without a shared record
//!   ae justify [reflexive|horizon|closed|reliance|force|drones|fiduciary|disputes|firms|restitution|compensation|compensation3|priority|strangers|consequences|burdens|promises|joint|labour|fraud|imposed|sale|capability|parties|necessity|surplus|parts|characterise|openness|cotenancy|reach|duties|labelled-table|premises]
//!              [--rounds T --standard S --defence --copyable --gifts
//!               --credit --retain --resets --lapse]
//!                                           the justification model (../docs/justification.md)
//!   ae write-golden DIR                     golden files not yet in DIR
//! An option a command doesn't know is an error (exit 2), so a renamed flag can't pass silently.
//! Threads: RAYON_NUM_THREADS.

use ae::ctx::Ctx;
use ae::params::Params;
use ae::search::{reach_with, show_example, show_reach};
use std::time::Instant;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let t = Instant::now();
    let cmd = args.first().map(String::as_str).unwrap_or("report");
    let tail = &args[1.min(args.len())..];
    if cmd == "justify" {
        print!("{}", ae::justify::run(tail));
        eprintln!("[{:.2}s]", t.elapsed().as_secs_f64());
        return;
    }
    if cmd == "colony" {
        // its own options: the engine's don't apply to it
        print!("{}", ae::colony_play::cli(tail));
        return;
    }
    let tail = &if cmd == "sim" {
        ae::sim::expand(tail).unwrap_or_else(|e| {
            eprintln!("ae sim: {e}");
            std::process::exit(2)
        })
    } else {
        tail.to_vec()
    };
    let (p, rest) = Params::parse(tail);
    // an option the command doesn't know is an error, not a default: a renamed flag must not pass silently
    let known: &[&str] = match cmd {
        "report" => &["--ablations"],
        "reach" => &["--maxd", "--no-store-last", "--fields", "--summary"],
        "sample" => &["--h", "--stories", "--seed", "--replay", "--reference-world", "--reference-nd", "--estimate", "--check", "--resample"],
        // `ae sim`'s own options (kept here: sim.rs is open in an editor)
        "sim" => &["--cast", "--count", "--end", "--h", "--hunt", "--intro", "--max", "--mixed", "--no-compensate", "--no-count", "--pick", "--plain", "--rogues-mine", "--scene", "--scenes", "--seed", "--showcase", "--speed", "--step", "--no-keys", "--tries", "--type", "--vs"],
        _ => &[],
    };
    if let Some(a) = rest.iter().find(|a| a.starts_with("--") && !a.contains(' ') && !known.contains(&a.as_str())) {
        eprintln!("ae {cmd}: unknown option {a}");
        std::process::exit(2);
    }
    match cmd {
        "report" => print!("{}", ae::report::report_from_args(tail)),
        "sim" => print!("{}", ae::sim::sim(p, &rest)),
        "sample" => print!("{}", ae::sample::cli(p, &rest)),
        "reach" => {
            let maxd = rest.iter().position(|a| a == "--maxd").map(|i| rest[i + 1].parse().unwrap());
            let store_last = !rest.iter().any(|a| a == "--no-store-last");
            let r = reach_with(&Ctx::new(p), maxd, store_last);
            print!("{}", show_reach(&format!("{p:?}"), &r));
            if let Some(i) = rest.iter().position(|a| a == "--summary") {
                let (n, c, bad) = ae::search::summary_check(&Ctx::new(p), &r, &rest[i + 1]);
                println!("summary {}: {n} states, {c} classes, {bad} classes whose states don't all behave alike", rest[i + 1]);
            }
            if rest.iter().any(|a| a == "--fields") {
                print!("{}", ae::search::field_profile(&r));
            }
        }
        "example" => print!("{}", show_example(&Ctx::new(p), rest[0].parse().unwrap(), &rest[1])),
        "table" => {
            println!("{}", ae::table::header());
            for row in ae::table::rows(&p, rest[0].parse().unwrap()) {
                println!("{row}");
            }
        }
        "variation" => print!("{}", ae::experiments::by_name(&rest[0]).expect("variation: world mistakes coalition defence evidence authority coverage deterrable revision dominance conventions mixed drones fleets")),
        "revision" => print!("{}", ae::evidence::revision_nd(rest[0].parse().unwrap(), rest[1].parse().unwrap(), rest[2].parse().unwrap())),
        "evidence" => print!("{}", ae::evidence::table(rest[0].parse().unwrap(), rest[1].parse().unwrap(), rest[2].parse().unwrap())),
        "write-golden" => {
            let dir = std::path::Path::new(&rest[0]);
            for (name, a) in ae::report::JOBS {
                let path = dir.join(format!("engine_{name}.txt"));
                if !path.exists() {
                    std::fs::write(&path, ae::report::golden(a)).unwrap();
                    eprintln!("wrote {}", path.display());
                }
            }
            for (name, a) in ae::justify::JOBS {
                let path = dir.join(format!("justify_{name}.txt"));
                if !path.exists() {
                    std::fs::write(&path, ae::justify::golden(a)).unwrap();
                    eprintln!("wrote {}", path.display());
                }
            }
            for name in ae::experiments::NAMES {
                let path = dir.join(format!("variation_{name}.txt"));
                if !path.exists() {
                    std::fs::write(&path, ae::experiments::by_name(name).unwrap()).unwrap();
                    eprintln!("wrote {}", path.display());
                }
            }
        }
        _ => {
            eprintln!("unknown command {cmd}");
            std::process::exit(2);
        }
    }
    eprintln!("[{:.2}s]", t.elapsed().as_secs_f64());
}
