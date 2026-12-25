//! Exhaustive enumeration of a coordination kernel aligned with argumentation ethics (../docs/kernel.md).
//!
//! Layout, in dependency order:
//! - `params`: the settings of a scenario family (`Params`): the world, and the rules that can be off.
//! - `grammar`: the meta-proposals a dysfunctional unit may make.
//! - `ctx`: `Ctx` = params + derived geometry; norms and every check on them (safety, prudence).
//! - `state`: `State`, moves, labels.
//! - `engine`: one round.
//! - `outcome`: typed conclusions (`Outcome`) and their wording.
//! - `search`: exact counting, closure over all horizons, traces, report text.
//! - `report`: kernel reports and the golden files that pin them.
//! - `experiments`: studies built on the engine.
//! - `evidence`: the rules of proof without a shared record (a separate model).
//! - `justify`: the justification model: two robots, both bodies and one good; which norms survive the
//!   presuppositions of argumentation, its self-application test, and the closed form.
//! - `colony`, `colony_law`, `colony_mind`, `colony_play`: `ae colony`, a small world to explore, apart from the
//!   engine: what happens in it, what the ledger says of it, its characters, and logs, replays and the screen.
//! - `table`: rows of (parameters, outcome, count) for analysis across parameters.
pub mod characterise;
pub mod colony;
pub mod colony_law;
pub mod colony_mind;
pub mod colony_play;
pub mod cotenancy;
pub mod burdens;
pub mod consequences;
pub mod ctx;
pub mod engine;
pub mod deviation;
pub mod duties;
pub mod dominance;
pub mod mixed;
pub mod custody;
pub mod evidence;
pub mod experiments;
pub mod grammar;
pub mod justice;
pub mod parties;
pub mod priority;
pub mod reach;
pub mod restitution;
pub mod strangers;
pub mod force;
pub mod justify;
pub mod necessity;
pub mod surplus;
pub mod openness;
pub mod outcome;
pub mod params;
pub mod report;
pub mod sample;
pub mod search;
pub mod sim;
pub mod state;
pub mod table;
pub mod second;
pub mod together;
pub mod wrongs;
