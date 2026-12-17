# Section 5 formalization

This directory formalizes the algebraic, differential, and Fourier-mode parts
of the first two identities of Lemma 5.1. The Lean toolchain is fixed by
`lean-toolchain`; the Mathlib revision is fixed by `lakefile.toml` and
`lake-manifest.json`.

With Elan installed, run from this directory:

```sh
lake exe cache get Mathlib/Analysis/Distribution/FourierSchwartz.lean
lake build
```

- `Section5.lean`: the explicit matrix TT projector, its longitudinal
  kernel, the Levi-Civita contraction and the algebraic-jet remainder.
- `Differential.lean`: for three commuting derivations in a commutative
  ring, the corrected weighted Laplacian is proved symmetric,
  divergence-free and trace-free. The derivative calculation proves the
  electric remainder and its TT property; the projected forms use only
  the stated structural projector or mode interface.
- `Fourier.lean`: the actual Mathlib Fourier transform of Schwartz
  functions on Euclidean 3-space. Every nonzero frequency has a verified
  unit direction and nonzero symbol scale. The transform takes TT data
  to transverse, trace-free modes and symmetric gradients to longitudinal
  modes. The explicit pointwise projector therefore fixes the former and
  kills the latter. It commutes with the negative Laplacian multiplier,
  which is proved to be `(2π)^2 ‖ξ‖^2` in Mathlib's convention.
  `ft_project_of_tt_minus_grad` checks the resulting mode identity for
  actual Schwartz tensors with a TT representative.

The analytic scope is pointwise Fourier modes. The global
Schwartz-to-Schwartz projector on the annular Fourier-support core, its
support and smoothness, and the concrete realization of the quadratic
lapse across both files are not yet constructed. The magnetic identity,
Hamiltonian flow, and modular theorem are not claimed at this stage.

`lake build` was tested with Lean 4.24.0. The inspected theorems depend only
on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
