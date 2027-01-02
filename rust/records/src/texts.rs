//! The full texts of the results, as far as the records need them: which other results each of them names.
//! They are written by hand in docs/results/. A result may lean on another one in its full text only, and then its `on` and `see` don't tell.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

/// Every page that has full texts.
pub const PAGES: [(&str, &str); 8] = [
    ("001-050", include_str!("../../../docs/results/001-050.md")),
    ("051-100", include_str!("../../../docs/results/051-100.md")),
    ("101-150", include_str!("../../../docs/results/101-150.md")),
    ("151-200", include_str!("../../../docs/results/151-200.md")),
    ("201-250", include_str!("../../../docs/results/201-250.md")),
    ("251-300", include_str!("../../../docs/results/251-300.md")),
    ("301-350", include_str!("../../../docs/results/301-350.md")),
    ("withdrawn", include_str!("../../../docs/results/withdrawn.md")),
];

/// The full text of each result that has one.
fn texts() -> impl Iterator<Item = (u32, &'static str)> {
    PAGES.iter().flat_map(|(_, page)| page.split("<a id=\"").skip(1)).filter_map(|part| {
        let (n, text) = part.split_once("\"></a>")?;
        Some((n.parse().ok()?, text))
    })
}

/// Whether the full text of this one says what its check can't see.
pub fn names_limits(n: u32) -> bool {
    static SAID: OnceLock<BTreeSet<u32>> = OnceLock::new();
    SAID.get_or_init(|| texts().filter(|(_, t)| ["imits:", "imit:", "doesn't show:"].iter().any(|w| t.contains(w))).map(|(n, _)| n).collect()).contains(&n)
}

/// The results whose full text says that something in them was decided, or isn't derived (#613).
pub fn decided() -> impl Iterator<Item = u32> {
    texts().filter(|(_, t)| ["*Decided*", "made here, not derived", "Confirmed by the author"].iter().any(|w| t.contains(w))).map(|(n, _)| n)
}

/// The results that the full text of this one names.
pub fn named_by(n: u32) -> &'static BTreeSet<u32> {
    static NAMED: OnceLock<BTreeMap<u32, BTreeSet<u32>>> = OnceLock::new();
    static NONE: BTreeSet<u32> = BTreeSet::new();
    NAMED.get_or_init(|| texts().map(|(n, text)| (n, crate::check::numbers(text))).collect()).get(&n).unwrap_or(&NONE)
}

#[test]
fn every_full_text_is_read() {
    let there: BTreeSet<(u32, &str)> = PAGES.iter().flat_map(|(page, text)| text.split("<a id=\"").skip(1).filter_map(|t| Some((t.split('"').next()?.parse().ok()?, *page)))).collect();
    let said: BTreeSet<(u32, &str)> = crate::results().filter(|r| !r.full.is_empty()).map(|r| (r.n, r.full)).collect();
    assert_eq!(said.difference(&there).collect::<Vec<_>>(), Vec::<&(u32, &str)>::new());
    // and it finds what the lists don't tell
    assert!(crate::results().any(|r| named_by(r.n).iter().any(|k| *k < r.n && !r.on.contains(k) && !r.see.contains(k))));
}
