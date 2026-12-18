# Formalization on the Schwartz TT core

This directory formalizes Lemma 5.1 (equations 5.2–5.5), Proposition 5.2,
and Lemma 5.3 on the compact-frequency Schwartz TT core, and the
one-particle calculation in Lemma 6.1 on that same core. The Lean toolchain is fixed by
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

- `Lemma51.lean`: the supplied additive commutation-relations proof for
  all four identities, using the common `Graviton.Axis` from `Section5`.
  The component space is an additive integer module and does not require
  a multiplicative unit.
- `Lemma51Core.lean`: instantiates those relations on the actual scalar
  Schwartz submodule with compact Fourier support disjoint from zero.
  The concrete derivatives and lapse multipliers obey the verified
  commutators. A finite union of the component supports gives the common
  support needed to apply the position-space projector; it satisfies
  additivity, fixes TT, kills symmetric gradients, and commutes with the
  negative Laplacian. `ball_lemma_5_1` proves (5.2)–(5.5) for nonzero
  radius and TT core input, with no abstract projector hypotheses.

- `InverseLap.lean`: constructs the genuine inverse of the negative
  Laplacian on the same scalar core by the reciprocal Fourier symbol.
  The singular symbol is harmless where the Fourier transform vanishes
  near zero. Both inverse identities are proved; the inverse commutes
  with the derivatives and preserves TT.
- `HamiltonianFlow.lean`: defines the corrected metric velocity and
  the shared momentum velocity from the explicit Hamilton equations of
  Proposition 5.2. Both velocities are TT. On taking the curvature
  variation the correction cancels the electric `P/R`; without it that
  residual is present. The magnetic equation is the unmodified local
  Weyl equation. Electric data determine the metric and magnetic data
  determine TT momentum on this core.

- `CorePairing.lean`: realizes the real L² pairing of Schwartz components
  as their integral; proves integration by parts, the weighted gradient
  identity and symmetry of the inverse Laplacian without assuming a
  Plancherel theorem for these identities.
- `Variation.lean`: identifies the quadratic form with the integrated
  gradient, momentum and inverse-Laplacian blocks of the paper, using
  the real inner product on the complexified core. For real data this
  is the ordinary real pairing. The explicit directional derivative is
  proved along real affine lines by `integratedEnergy_firstVariation`.
  It gives the unprojected pairings with ½ L_N h and
  2(Np − R⁻¹ D⁻²p), including the overall κ normalization.

- `CoreParseval.lean`: proves preservation of the real L² pairing on
  Schwartz functions using Fourier inversion, conjugation, and the
  Fourier-integral interchange. The explicit TT matrix projector can
  consequently be removed from either slot of the spatial L² pairing
  when the other slot is TT.
- `ReducedHamiltonian.lean`: identifies the actual first variation with
  the reduced symplectic pairing of the explicit velocity against all
  TT variations. It proves uniqueness of the TT velocity when κ is
  nonzero and uniqueness of the normalized quadratic form generating
  the stated Weyl flow. Nondegeneracy uses the actual L² norm, and
  uniqueness of the form uses its degree-two scaling along each ray.

- `DualMomentum.lean`: expands the curl square columnwise and performs
  two spatial integrations by parts. The TT divergence eliminates the
  derivative terms and the lapse Hessian gives `−‖Z‖²/R`.
  `dualPotential` is a two-sided inverse of curl on TT data, with
  `‖Z‖² = ⟨P,D⁻²P⟩`. The theorem `quadraticEnergy_dual` proves the
  identity `Q = H_dual` of Lemma 5.3, with the same normalization
  and domain as Proposition 5.2.

This completes the classical quadratic Hamiltonian construction of
Section 5 on the stated TT core.

- `OneParticleFourier.lean`: verifies the Fourier formula for the lapse
  and the componentwise weighted Laplacian, using physical momentum
  `k = 2πξ` relative to Mathlib Fourier frequency `ξ`.
- `RadialMultiplier.lean`: constructs the powers `D^a` on the same
  annular Schwartz core, proves their composition law and the
  three-dimensional radial product rule, and proves `D N D = L_N + 1/R`.
- `OneParticleCore.lean`: realizes the projected `k_R` of Lemma 6.1,
  proves that it preserves TT data, is symmetric for the real L² pairing
  on the complexified core, and gives the velocity `−i k_R u` in the
  paper's complex coordinate. The two diagonal energy contributions
  agree with the quadratic Hamiltonian with its original normalization.

- `OneParticleReality.lean`: identifies position-space reality with
  Hermitian symmetry under frequency reversal. The radial powers, the
  weighted Laplacian and the explicit TT projector preserve reality.
  For real canonical data this kills the mixed energy terms exactly.
  The complex L² pairing gives the paper's unscaled energy identity;
  the real-valued energy also has the stated √(κ/ħ) normalization.

- `RadialLiouville.lean`: the projector direction is constant on positive
  rays. With the angular eigenvalue as a parameter, the two D^(-1/2)
  factors give the radial coefficient `λ + 5/4`. The Liouville transform
  then gives `4λ + 35/4`, preserves the weighted L² norm (with the actual
  substitution Jacobian), and is invertible on the positive half-line.
  Both directions preserve smooth profiles supported in a compact
  subinterval. The inverse-square threshold and the quadratic lower
  bound at infinity are verified as inequalities.

- `RadialEndpoint.lean`: at zero, the precise sector potential dominates
  the critical inverse-square potential on an explicit interval.
  A comparison using the Wronskian then forces any real solution with
  the displayed matching initial data to dominate `x^(-1/2)`.
  Its square is not integrable. The actual existence of a solution
  supplying those matching data is established below. At infinity, two real solutions with finite weighted
  derivative energy and finite L² mass have zero Wronskian, because a
  nonzero constant Wronskian would force an integrable majorant of
  `1/x`. The finite-interval cutoff identity is also verified.
- `RadialInfinity.lean`: uses the explicit cutoff
  `(1 - b/x)(1 - x/c)/x` on `[b,c]`. The uniform estimates and an
  exhaustion of the positive half-line imply square integrability of
  `y'/x` for every real L² zero-energy solution on a tail. The Wronskian
  of any two such L² solutions consequently vanishes, with no separate
  derivative-integrability hypothesis. In particular, a nondegenerate
  fundamental pair for the sector cannot consist of two L² solutions.

- `RadialInitialValue.lean`: constructs a real solution for arbitrary
  initial position and derivative at any positive point, for every
  potential continuous on the positive half-line. On each compact
  interval, Picard–Lindelöf is applied to a clipped system and a
  Grönwall bound removes the clipping. Overlap uniqueness gives one
  solution on the entire open half-line. The sector therefore has an
  actual non-L² zero-energy witness in every left neighborhood of zero,
  and a non-L² witness at infinity from a fundamental pair with
  Wronskian one at its initial point.

- `WeylParameter.lean`: a nondegenerate L² pair at one complex spectral
  parameter transports square integrability to every solution at another
  parameter. The proof differentiates the variation-of-parameters
  coefficients and uses an integrating factor with an integrable bound.
  The zero-energy witnesses then rule out a nondegenerate L² pair at
  either endpoint for every complex parameter. Initial-data uniqueness
  converts the zero Wronskian to proportionality to any nonzero L²
  solution on the corresponding interval.

This verifies Weyl's at-most-one condition at both endpoints at the
ODE level.

- `RadialMinimal.lean`: places the radial Schrödinger expression on
  the actual complex half-line L² space. Smooth compact tests have
  unique representatives and a dense image. The proof uses integration
  by parts for symmetry and the fundamental lemma for density.
  Mathlib's partial linear maps give the adjoint and the closed minimal
  operator. The adjoint graph is characterized by the weak equation
  against the same compact tests. The sign and scale connecting the
  Schrödinger expression to the paper's Liouville normal expression are
  checked explicitly.

The passage from the weak adjoint equation to classical solutions,
essential self-adjointness, angular completeness, and the modular
identification are not claimed here.

## Invariant-flow shortcut (operator lemmas)

`FlowClosure.lean` gives an alternative abstract route. For a known
self-adjoint generator, density of a single shifted range of its
restriction gives a graph core. A weak pairing identity on that graph core
places the symmetric test operator inside the generator. If the graph
core also lies in the test operator's graph closure, the two closures
agree. The approximation lemma requires convergence of both entries
and specifies the limiting operator value.

The supplied `FlowCore.lean` proves the deficiency equation has only
the zero solution on a dense norm-bounded invariant flow core.
`FlowShortcut.lean` uses that result to prove density of the shifted range
and to close the complete abstract argument. Once the weak pairing
puts the test operator inside the given generator, the cutoff hypothesis
only needs convergence of the images: the generator's closed graph
identifies the limiting value.

These are conditional operator lemmas, not the identification with the
conformal generator. The local spacetime pairing, transport and
cyclicity on the chosen invariant core, and the physical Fourier-cutoff
bounds must be supplied separately. The shortcut does not use the
radial endpoint analysis or angular spectral completeness.

## Fourier cutoff for the invariant-flow route

`FourierCutoff.lean` constructs explicit two-scale smooth annular cutoffs
and puts punctured-smooth Fourier profiles into the same compact-frequency
Schwartz core. The construction preserves TT. The exact Cartesian product
rule is checked for the weighted operator and for the actual projected
`kCore`; no angular harmonic decomposition is used. Off the origin the
cutoffs eventually equal one on a neighborhood, so the Fourier image of
each approximant eventually equals the uncut differential expression at
that point.

The cutoff approximants converge componentwise in Fourier L². For the
images, a separate theorem makes the remaining analytic input explicit:
an L² uncut image and an L² majorant of the cutoff error imply L² image
convergence. The pointwise identity does not prove those bounds for the
physical curvature vectors, or identify the image with the conformal
generator. [The accompanying analytic estimate](FourierCutoffEstimate.md)
derives a majorant, conditional on the polar-profile derivative bounds.


`FourierCutoffBounds.lean` proves the uniform first- and second-order
bounds for the explicit cutoffs. For the Cartesian weighted jet of the
projected inner half-power, order r at zero and order r⁻² at infinity
suffice: the theorem derives a square-integrable majorant, proves
integrability of the uncut image, and takes the limit of both graph
entries in the nine-component Fourier Hilbert sum. No L² input for the
operator images is assumed. To apply the theorem to the local flow
core, the endpoint jet bounds must still be derived from the actual
spacetime curvature smearing. The local pairing with the conformal
generator remains separate.

## Curvature smearing on the massless cone

`CurvatureCone.lean` restricts spacetime Fourier Schwartz tests to the
massless cone and proves rapid decrease of their weighted Cartesian
derivatives through second order, without assuming that the restriction
is Schwartz at the apex. Positive-ray homogeneity controls the angular
coefficients by bounding their jets on the compact unit sphere.

`CurvatureSmearing.lean` implements the paper's electric/magnetic cone
formula. The projected inner half-power is an explicit finite sum of degree-one coefficients times
restricted spacetime Schwartz tests. Its endpoint estimates therefore
follow from the cone bounds and feed the graph-approximation theorem.
`CurvatureSpacetimeIntegral.lean` derives the cone formula from
time-smearing the electric and magnetic spatial Fourier modes. It
proves that replacing the max norm on spacetime coordinates by the
Euclidean norm preserves the product Lebesgue measure, so the Fubini
calculation introduces no scaling factor. The positive time phase
evaluates the spacetime Fourier transform at negative temporal
frequency. Compactly supported smooth component tests enter via
their Schwartz extension.

`CurvatureInput.lean` discharges the graph theorem's input hypotheses for
symmetric electric and magnetic component tests. The normalized Fourier
curl preserves each symmetric TT fiber, and the cone amplitude vanishes
at zero frequency. The existing endpoint bounds give an L² majorant
proportional to `(1 + ‖ξ‖)⁻²`. Thus `symmetricTimeSmearing_graph_approx`
approximates the directly time-integrated input and its operator image in
the Fourier Hilbert sum without separate TT or L² assumptions on the
smearing. The symmetry hypothesis is on the test tensors and is preserved
by the spacetime Fourier transform. The local pairing with the conformal
generator remains separate.

## Local generator pairing

[LocalPairingRoute.md](LocalPairingRoute.md) records the short local
comparison. `LocalEnergy.lean` proves the fixed-box divergence step
and the weighted forward uniqueness criterion. `CurvatureEnergy.lean`
derives the pointwise weighted balance for the symmetric E/B equations,
including the actual cone cutoff. `CurvatureIntegral.lean` integrates
that balance and proves two-sided diamond uniqueness for ambient C¹
fields with the equations assumed only on the open diamond.
`LocalPairing.lean`
proves the differentiated covariance identity for null tests and the
extension from real pairings on smear generators to the complex formal
adjoint relation. `ConformalVariation.lean` feeds compact residual tests
and matching slice data to the uniqueness theorem, and transports field
equality through compact smearing. `ConformalCoreSlice.lean` checks
the concrete canonical velocity against the slice coefficients.
`FreeNullCone.lean` gives the angular projection identity and the
projected symbol cancellation. `FreeNullTest.lean` proves the
actual spacetime equation-transpose test has zero smear, and
preserves symmetry and support. `CurvatureTestTranspose.lean` derives the
weak equation using tensor integration by parts, and
`CurvaturePairing.lean` proves the local formal-adjoint relation from
the physical test covariance, transpose, and smearing representation.
`FreeFieldPairing.lean` proves the free-wave real smearing
representation in the ambient Fourier L² space on the annular TT core,
including the canonical velocity. `FreeFieldEvolution.lean` proves
joint C¹ regularity and the actual E/B curl equations by dominated
differentiation. `FreeFieldInitial.lean` identifies the time-zero
fields with the canonical electric and magnetic curvatures.
`PhysicalFourierSpace.lean` completes the annular TT Fourier core
inside the ambient L² space and places symmetric smears and their
graph limits in that completion. `PhysicalLocalPairing.lean` uses
these results to specialize the local formal-adjoint step to the
concrete Hilbert space. Its test-flow, covariance, localized
generator-domain, and geometric transposition inputs remain explicit.
Only real tests are used for the real smearing identities; complex
linearity is used at the generator-span step.

## One-particle modular identification

`ModularIdentification.lean` compares the two generators by differentiating
the conserved inner product on their two domains. Combined with the
concrete finite-Weyl closure, it identifies the annular closure with the
normalized one-particle modular logarithm, given the explicit §3
representation and spectral inputs. [The scope and convention notes](ModularIdentification.md)
separate the Lean theorem from the external net and Fock results.

`lake build` was tested with Lean 4.24.0. The inspected theorems depend only
on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
