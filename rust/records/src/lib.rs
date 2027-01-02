//! What the project holds, as data: every premise, every result and every decision, with what it rests on, what it changed and who has reviewed it.
//! **This is the source.** The tables of the pages in `pages::PAGES` are printed from here (`ae records write`), and a test fails if they say otherwise. So whoever changes a page changes it here.
//!
//! - `premise.rs`, `premises.rs`: the premises. A record names one by a value of `Id`, so none can rest on a premise that doesn't exist.
//! - `result.rs`, `results/`: the results, a file for each hundred.
//! - `texts.rs`: which results the full texts in docs/results/ name.
//! - `decision.rs`, `decisions.rs`: the decisions, with their rivals in words. Their rules as code are in ../justify/src/second/decided.rs.
//! - `grounds.rs`: what each decision follows from, or that it is a choice of its own, and which refusable premises are at the bottom.
//! - `model.rs`: the model itself: the eleven sentences, what follows, what they cost, who can refuse what, and what may be done to whom; four critics, and where each can refuse something.
//! - `claims.rs`: what supports each claim of the papers and the README, for docs/assurance.md.
//! - `criticisms.rs`, `questions.rs`: what is said against the model, and what it doesn't decide yet, with how each stands.
//! - `literature.rs`: what others have published, claim by claim. `papers_read.rs`: what our papers said of each result that was changed.
//! - `one.rs`: decisions that are cases of one rule.
//! - `check.rs`: what has to hold of all this together: nothing named that isn't there, and nothing left standing unread on something that was changed.
//! - `ask.rs`: questions to it (`ae records`): what rests on a premise, what a result changed, what two records have in common.
//! - `pages.rs`: how the pages are printed.

pub mod ask;
pub mod check;
pub mod claims;
pub mod criticisms;
pub mod decision;
pub mod decisions;
pub mod grounds;
pub mod literature;
pub mod model;
pub mod one;
pub mod pages;
pub mod papers_read;
pub mod premise;
pub mod premises;
pub mod questions;
pub mod result;
pub mod results;
pub mod texts;

pub use {decision::Decision, premise::{Id, Kind, Premise}, result::{Result, Standing}};

/// Every result, in order.
pub fn results() -> impl Iterator<Item = &'static Result> {
    results::ALL.iter().flat_map(|part| part.iter())
}

/// The result of that number.
pub fn result(n: u32) -> Option<&'static Result> {
    results().find(|r| r.n == n)
}
