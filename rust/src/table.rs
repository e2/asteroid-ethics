//! Rows of (parameters, horizon, outcome, count): the raw material for asking which parameters lead to
//! which end states. Every parameter is a column, every failure atom a 0/1 column, so the rows can be
//! grouped or correlated without parsing text.

use crate::ctx::Ctx;
use crate::outcome::{Outcome, FAIL_TEXT};
use crate::params::{Params, RULES};
use crate::search::run;

pub fn header() -> String {
    let mut h: Vec<String> = ["nf", "nd", "nl", "defence", "surcharge", "disguise", "wills", "ostracism", "admission", "classes", "j3_order", "A8", "K2", "K7", "J3", "record", "prepared", "late", "slips", "pledge", "h", "outcome", "success", "lost", "gap", "mistake"]
        .into_iter()
        .map(String::from)
        .collect();
    h.extend((0..FAIL_TEXT.len()).map(|i| format!("fail{i}")));
    h.push("count".into());
    h.join("\t")
}

fn b(x: bool) -> String {
    (if x { "1" } else { "0" }).into()
}

pub fn rows(p: &Params, h: usize) -> Vec<String> {
    let (res, _) = run(&Ctx::new(*p), h);
    let mut v: Vec<(Outcome, u128)> = res.into_iter().collect();
    v.sort();
    v.into_iter()
        .map(|(o, n)| {
            let mut cols: Vec<String> = vec![p.nf.to_string(), p.nd.to_string(), p.nl.to_string(), p.defence.name().to_string()];
            cols.extend([b(p.surcharge), format!("{:?}", p.disguise).to_lowercase(), b(p.wills), b(p.ostracism), b(p.admission), p.classes.to_string(), p.j3_order.to_string()]);
            cols.extend(RULES.iter().map(|r| b(p.rules.has(*r))));
            cols.extend([p.record.name().to_string(), b(p.prepared), b(p.late), p.slips.to_string(), p.pledge.to_string(), h.to_string()]);
            cols.extend([o.render(), o.success.map_or("-".into(), |s| format!("{s:?}")), o.lost.to_string(), b(o.gap), b(o.mistake)]);
            cols.extend((0..FAIL_TEXT.len()).map(|i| b(o.fails & (1 << i) != 0)));
            cols.push(n.to_string());
            cols.join("\t")
        })
        .collect()
}
