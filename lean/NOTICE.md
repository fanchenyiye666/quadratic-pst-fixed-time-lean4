# Source and modifications

This directory contains a local adaptation of [frederico-cancado/quadraticPST at 8f0e64b](https://github.com/frederico-cancado/quadraticPST/tree/8f0e64b582368ae7b08c6829145a46536c97c645). The original Lean sources are distributed under the [Apache License 2.0](LICENSE). The license text is preserved here. The project is related to the [quadratic construction by Cançado, Coutinho and Spier](https://hexagonmath.org/pdf/2612.02692v1).

The Lean proof modules retain the original `PST` namespace to reuse the proof infrastructure. The local Lake package is named `ternaryPST`. It builds by itself in this directory.

- Unchanged modules are `Basic`, `Width`, `Geometry` and `Dynamics`.
- Derived modules are `Layer`, `Scale`, `Budgets`, `Coins`, `Stages`, `Request`, `Pay`, `Lower`, `Flatten`, `Make`, `Expansion`, `Induction`, `Charge`, `Exchange`, `Join`, `Slice`, `Weighted`, `Assembly`, `Clones`, `Assemble` and `Upper`. The construction uses powers of three, modified divisibility and stock estimates, triples, a new width bound and larger cyclic blocks. The proof of the even case stops at a simple graph certificate with its width witness.
- New proof modules are `Walk`, `Fixed`, `Bit`, `Lift` and `Family`. The exact matrix statements in `Paper.lean` are specific to this project. The scalar exponential differentiation in `Walk` and the phase calculation in `Fixed` build on `Dynamics`. The Cartesian neighbor sum calculation uses the method of the original `Product` module.
- The audit and replay programs are derived from the upstream programs and check the new theorem names. The manifest keeps the pinned dependency revisions. The verification script is local to this adaptation.

The changes and fixed-time claims are the responsibility of this project. No endorsement by the upstream authors is implied.
