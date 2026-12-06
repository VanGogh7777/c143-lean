# Single-site identification of Bose–Hubbard graphs

This formalization accompanies Theorem 1 of Mark Gladden’s C143 v0.3,
*Single-site identification of Bose–Hubbard graphs: collective reconstruction
and low-excitation limits*. The [manuscript](paper/c143_manuscript_v0_3_finaldraft.pdf)
and the AbPh-owned Lean code are distributed under [Apache-2.0](LICENSE).

At common known finite order and common positive hopping and Kerr
coefficients, equality of both exact bounded root signals for all permitted
vacuum-started control histories at nonnegative durations implies
root-preserving isomorphism of the connected graphs. The site label `none`
is the root. The model keeps the root readout cutoff independent of the
total-number cap and uses the three settings and physical time convention in
Eqs. (1)–(4).

`Challenge.lean` states the result using limits of finite occupation-matrix
observations. `Solution.lean` proves agreement with both quadratures of the
actual uncapped evolution and invokes the finite recipe reconstruction.
`Audit.lean` checks the axioms of the target and its principal supporting
results. `lean-toolchain` and `lake-manifest.json` pin the Lean and Mathlib
environment.

The proof libraries use a bounded set of [Physicslib4 spectral modules](vendor/physicslib4/README.md)
distributed under their original [Apache-2.0 license](vendor/physicslib4/LICENSE).
Mark Gladden designed and directed the research and maintains the formalization
as `VanGogh7777`. AI systems assisted manuscript development and authored
Lean proofs under human direction.
