# Section 5 formalization

This directory formalizes the algebraic, differential, and Fourier-analytic parts
of the first two identities of Lemma 5.1. The Lean toolchain is fixed by
`lean-toolchain`; the Mathlib revision is fixed by `lakefile.toml` and
`lake-manifest.json`.

With Elan installed, run from this directory:

```sh
lake exe cache get Mathlib/Analysis/Distribution/FourierSchwartz.lean Mathlib/Analysis/InnerProductSpace/Calculus.lean Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean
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

- `Core.lean`: multiply by the TT symbol in Fourier space and use its
  smoothness away from zero. The input vanishes near zero; the output
  has support in the same compact set. This yields a genuine Schwartz
  tensor and, by inverse Fourier transform, a complex linear map on
  the compact-frequency core. On symmetric inputs its range is TT and
  it is idempotent. It kills symmetric gradients in its domain and
  commutes with the negative Laplacian as an operator, not only as a
  pointwise symbol. The electric operator identity follows when given
  the Schwartz-core realization of the product/gradient decomposition.

- `SmoothRing.lean`: realizes the differential-ring interface using
  smooth complex-valued functions on real Euclidean 3-space. Mixed
  derivatives commute by symmetry of the second Fréchet derivative.
- `Lapse.lean`: multiplication by a position coordinate is Fourier
  differentiation up to the verified nonzero constant. Differentiation
  cannot enlarge the compact Fourier support. This realizes multiplication
  by the quadratic lapse, contraction with its gradient, and the weighted
  differential operator on the same core.
- `BallElectric.lean`: identifies the explicit lapse with
  `(R² − ‖x‖²)/(2R)`, verifies its gradient and Hessian, and connects
  the differential-ring and Schwartz realizations. For TT core input
  and nonzero real radius, `ball_projected_weighted` gives the first
  projected identity and `ball_electric_operator` gives the second,
  with the term `T/R` and the Laplacian outside the actual projector.
  These results assume neither an abstract projector nor a
  product/gradient decomposition.

The core result does not claim a bounded operator on an ambient normed
space. The remaining curl identities of Lemma 5.1, the Hamiltonian flow,
and the modular theorem are outside this milestone.

`lake build` was tested with Lean 4.24.0. The inspected theorems depend only
on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
