# Contributing

The project's one rule: **every claim comes with a witness or a proof.** A refuted rule is printed with
the history where it fails, and a passing one is checked over every history within stated bounds, or
proved in Lean for all of them. A claim without either is a hypothesis, and is labelled as one.

## Ways to help

**Raise an objection.** Open an issue saying what you think is wrong. You don't need to know which
premise it attacks; working that out is part of the job. Issues are the most useful contribution, and
the easiest.

**Encode an objection.** Most objections turn into one of three things:
- a **named rule**: a norm someone proposes. Add it to the rules in `rust/src/justify.rs`, or to a sibling
  module such as `parties.rs` or `necessity.rs`, as a `Rule { name, ae, f }`. Run it to get the witness.
- a **rival reading** of what arguing presupposes: an option in `Opts`, with a report that runs both
  readings side by side (see `capability` or `necessity`).
- a **rival standard** for which dialogues count: a `Standard`. It must also be added to the Lean
  executable standards and shown to fail its own test (`rivals_every_length`).

Then add the result to `docs/premises.md`, with its premises, evidence and the criticism it answers.

**Add a source.** Read a text for or against argumentation ethics and add a row to `docs/literature.md` for
each distinct claim (see "Adding a source" there). Quote only what you have read, with page numbers.

**Prove something.** The extensions (gifts, credit, restitution, parties, necessity) are checked within
bounds, not proved. A Lean statement and proof of any of them, at every length, moves a result from E to L
in the ledger. Lean 4 only, no libraries: `cd lean && lean Justify.lean` must print nothing, and `sorry`
is not accepted.

**Find an edge case.** A scenario where the rules say something surprising is valuable whether the
rules turn out right or wrong. Describe it in an issue; if you can, add it as a golden file (below).

## Working on the code

```sh
cd rust
cargo build --release
cargo test --release             # the golden files and the justice properties
AE_GOLDEN_ALL=1 cargo test --release   # also the slow ones (minutes)
```

Every report is pinned by a golden file in `rust/tests/golden/`. After a deliberate change:
1. move the affected files out of the folder;
2. run `./target/release/ae write-golden tests/golden`, which writes only missing files;
3. review the diff: a change should add or alter only the lines you meant to.

New `ae justify` commands get a job in `justify::JOBS`, so their output is pinned too.

## Style

- Results in the docs say what is shown, from which premises, and with what evidence. Don't overstate:
  a result checked at three rounds is not "proved".
- Commits separate logically unrelated changes, and their messages say what changed and why.

## License

By contributing you agree that your code is licensed under MIT OR Apache-2.0, and your prose under
CC BY 4.0, as described in the README.
