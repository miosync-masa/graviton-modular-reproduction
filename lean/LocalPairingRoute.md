# Local generator pairing on the diamond

The invariant-flow proof needs the formal-adjoint identity between the
localized curvature core and the annular Fourier core. It must not
presuppose that annular Fourier vectors lie in the domain of the
conformal generator. The two sides can instead be compared as smooth
curvature fields.

## Null tests and the local Cauchy comparison

Use the real smearing convention of the paper. Let V be the spacetime
curvature-smearing map and let T_s be the compact-test action on the open
diamond. Write A for its derivative at zero. The transpose of the free
equations on symmetric test pairs is

    Dᵗ(P,Q) = (−∂ₜP + symcurl Q, −∂ₜQ − symcurl P).

The signs follow by time integration by parts and formal
self-adjointness of spatial curl on compact tests. Pairing against
symmetric tensors allows the curl to be symmetrized. The free equation
and smearing identity give V(Dᵗψ) = 0. Covariance implies
V(T_s Dᵗψ) = U(s)V(Dᵗψ) = 0. Differentiating the smeared test path gives
V(A Dᵗψ) = 0. In particular this step does not differentiate U(s) on
the annular data u.

The smooth field Aᵗ C_u therefore solves the **symmetric** first-order
system: its pairing with every Dᵗψ vanishes, and smoothness upgrades the
distributional equations to pointwise ones. The required geometry at
t = 0 is the paper's local conformal formula. The equal-time Hamiltonian
calculation identifies those initial data with those of C_{−i k_R u}
on the open ball. The two fields must agree on the diamond if the
following energy argument applies to their smooth difference.

## Fixed-domain energy

For the real symmetric difference (E,B), set

    e = Σⱼ (|Eⱼ|² + |Bⱼ|²),    F = 2 Σⱼ Bⱼ × Eⱼ,

where j indexes columns. Contracting a symmetric tensor with symcurl
is the same as contracting it with curl, so the symmetric equations give
∂ₜe = div F. The cross-product inequality and 2ab ≤ a² + b² give |F| ≤ e.
No separate transversality assumption on the difference is needed.

For 0 ≤ t and ρ < R, use
rδ(x) = sqrt(|x|² + δ²) and w = χ(ρ − t − rδ(x)), where
χ(z) = (max(0,z))². This weight is C¹ with χ′ ≥ 0 and
|∇rδ| ≤ 1. The products with the energy and flux extend by zero,
with compact support strictly inside the spatial slice of the diamond.
Strict inequality ρ < R also leaves room for a two-sided time
neighborhood at t = 0. On any compact time interval before ρ this
supports differentiation of the weighted integral and eliminates the
boundary contribution in spatial integration by parts. Thus

    d/dt ∫ w e = ∫ χ′ [−e + ∇rδ · F] ≤ 0.

The integral is nonnegative and zero initially, so continuity implies
e = 0 wherever w > 0. At any given interior point choose ρ strictly
between t + |x| and R, then δ > 0 small enough that w > 0 there. The
argument for negative time reverses F. No limit in δ or differentiating
integrals on moving spheres is needed.

## Return to the operator problem

Smearing the local field equality with a compact real test Φ gives
Re ⟨i k₁ VΦ,u⟩ = Re ⟨VΦ,−i k_R u⟩. With the inner product linear
in the second argument, this identifies imaginary parts; using iu as
well identifies real parts. Extend from the real smear generators to
their complex span by sesquilinearity. This is the formal adjoint
condition in FlowShortcut.

**Formalization status.** `CurvatureEnergy.lean` derives the classical
energy and flux identities from the pointwise symmetric E/B curl
system. It differentiates the concrete cone weight, including where it
switches off, and computes the pointwise weighted product rule for the
difference of two fields. It also turns vanishing difference energy into
equality of both fields.

`CurvatureIntegral.lean` constructs local time-derivative bounds by
compactness, integrates the weighted balance over a fixed box, and
shows that the face flux is zero for the chosen box. The resulting
comparison `c1_curvature_eq_in_diamond` needs only ambient C¹
regularity, the symmetric equations on the open diamond, and matching
data on the initial open ball. No equation is imposed where the
cutoff is inactive. Time reversal changes the sign of the magnetic
field, so the same estimate also proves uniqueness in the past half.

`ConformalVariation.lean` verifies the electric and magnetic
Lie-derivative signs on the initial slice. It promotes vanishing
integrals against compact scalar tests to the classical symmetric
E/B equations and feeds those equations and matching slice data to
the two-sided uniqueness theorem. It then transfers the equality
of the local fields through real compact spacetime smearing to the
abstract formal-adjoint condition. `ConformalCoreSlice.lean` matches
the geometric coefficients to the actual corrected Hamiltonian
velocity on the annular core, in the same coordinate in which the
velocity is `-i k_R u`.

`FreeNullCone.lean` proves that TT projection commutes with the
symmetrized angular curl and that the projected equation-transpose
symbol cancels. `FreeNullTest.lean` takes actual spacetime Schwartz
derivatives in the chart of the time-smearing theorem, verifies the
negative time frequency and the spatial symbols, and proves that the
transpose test has zero curvature smear, including at zero momentum
and in the Fourier Hilbert sum. The transpose preserves symmetry and
a common closed support, and so applies to smooth tests compactly
supported in the open diamond.

`CurvatureTestTranspose.lean` proves the full componentwise
test transpose by compact integration by parts. In the spatial curl,
the minus from integration by parts cancels the Levi-Civita index
exchange. A localized compact test pair stays localized under the
transpose. `CurvatureResidualProbe.lean` uses symmetric component
probes to recover the pointwise real residual from its vanishing
weak pairings.

`CurvaturePairing.lean` connects the spacetime smearing chart to the
real fields and proves `local_generator_pairing`. The theorem takes
the geometric test action and its field/test transposition, the
one-particle smearing/inner-product representation, and the matching
free initial data as explicit inputs. The proof uses the actual
free null tests and tensor transpose to derive the weak equation,
the compact test probes to get the classical equation, and the
two-sided diamond uniqueness theorem to conclude the complex local
formal-adjoint identity. It does not assume this identity or that the
annular vectors are in the domain of the conformal generator.

`FreeFieldAmplitude.lean` identifies the adjoints of the angular
symbols: on TT amplitudes the electric field has factor p^(3/2),
and the magnetic field has the additional angular cross product
with the opposite sign to the magnetic test map. The amplitudes
are integrable because the Fourier core has compact annular support.
They satisfy the two curl equations at the symbol level.

`FreeFieldPairing.lean` constructs the inverse-cone electric and
magnetic waves and proves the actual spacetime smearing identity
against their real parts for real symmetric tests. The proof
identifies the ambient Fourier L² inner product componentwise and
uses Fubini with an integrable product majorant. The same result
applies to the Fourier-core velocity -i k_R u.

The inverse-cone fields are jointly C¹ and obey the actual E/B
curl equations (`FreeFieldEvolution.lean`). Fourier inversion recovers
the canonical curvatures at time zero (`FreeFieldInitial.lean`).
The ambient Fourier space contains the Hilbert completion of the
annular TT core; actual symmetric smears and their graph limits
are in that closed subspace (`PhysicalFourierSpace.lean`).

`PhysicalLocalPairing.lean` connects this realization to the local
comparison, with the free equation, its slice identification and the
two smearing inner products supplied by the preceding theorems.
The geometric variation and real test action, their transposition
and covariance, and the corresponding generator/domain inputs are
not constructed by this step. In particular the final equality of
closed operators and the identification with Hislop's realization
are not asserted by the Fourier-space construction alone.

`DiamondTestTransport.lean` starts the geometric transpose. For the
quadratic diamond vector in the actual spacetime chart, each of the
four diagonal derivatives is σ = −t/R, so div ξ = 4σ. Taking the
normalized field-side scalar weight +3σ as input, the scalar compact
test action is −ξ·∂ − σ. The theorem proves the integral transposition
against C¹ fields and that the test action preserves its support.
The symmetric boost is skew under the bilinear tensor contraction;
the E/B block, which exchanges fields with opposite signs, is
therefore its own transpose. These are infinitesimal calculations:
they do not identify the finite geometric action or show the strong
derivative of a smeared finite-flow test path.

`DiamondFiniteFlow.lean` gives the Cartesian diamond flow for every
real rapidity. With b = (exp s − 1)/(exp s + 1), each null coordinate
u = t ± r is transformed by (u + Rb)/(1 + bu/R). Its cross ratio
(R+u)/(R−u) is multiplied by exp s. This proves preservation of
the open diamond, the full group law and the inverse, including the
spatial origin. Differentiation gives the diamond vector field at
all parameters. The inverse-flow scalar test path has the previous
scalar transpose as its pointwise derivative in the smearing chart.
Finite Lorentz mixing, the conformal Jacobian for the full tensor
transpose, and differentiation in the one-particle norm are separate.

`DiamondFiniteMixing.lean` constructs the nonsingular Cartesian radial
spin matrix on E+iB, verifies complex orthogonality, symmetry/trace
preservation and the finite Hermitian transpose, and differentiates at
the identity to recover both signed boost terms. The identification
with the normalized Jacobian pullback of the spacetime Weyl tensor is
not assumed proved by this matrix calculation.

`SmearingStrongDerivative.lean` gives a componentwise Taylor remainder
criterion for a strong derivative in the physical Fourier Hilbert
completion, applied to the actual curvature smearing. The test itself
and its fourth time derivative control the cone profile through L¹
norms, providing a route from compact-test Taylor remainders to this
criterion. This is distinct from proving the required uniform Taylor
bounds for the full finite geometric test path.

`FlowSelfAdjoint.lean` uses the supplied invariant-flow argument to
construct the self-adjoint closure of the local-core restriction.
Conservation of inner products implies symmetry; the bounded-flow
deficiency argument makes the two shifted ranges dense; closedness
and the shifted graph estimate then give surjectivity. The theorem
`shortcut_closure_without_generator` feeds that closure directly
into `shortcut_closure`: its conclusion is
`A.closure = S.closure` and self-adjointness of `A.closure`, without
supplying a separate self-adjoint extension or using Stone's theorem.
The concrete local flow, its differentiability and preservation of
inner products, the local core's density, the formal-adjoint pairing
and the graph approximation are still inputs. The modular-flow
identification is not a conclusion of this operator lemma alone.

For the finite tensor test action, the bilinear transpose already
proved in `DiamondFiniteMixing.lean` first yields O(s,q)ᵀ acting on
the test. Writing it as O(-s, φ_s q) uses the spin cocycle and
orthogonality. The scalar factor Ω_{-s} also needs the change of
variables with Jacobian Ω_s^4 and the reciprocal-scale identity.
The numerical finite-field checks are not proofs of these test
identities or of the uniform L¹ Taylor estimates.

`FiniteCurvatureTests.lean` implements the inverse-flow formula using
the scalar scale and the finite spin matrix on the bilinear dual
P−iQ. It zero-extends outside the diamond. Over a bounded parameter
interval, the forward flow of the original compact support lies in
one compact subset of the open diamond. This controls the extension
across the boundary and yields a jointly smooth real symmetric
Schwartz test path.

`FiniteTestTaylor.lean` obtains an O(s²) L¹ remainder by twice using
the mean value estimate on a fixed compact support. Symmetry of the
second Fréchet derivative commutes the parameter derivative past the
four chart-time derivatives needed in the Fourier estimate.
`FiniteTestStrong.lean` applies this to the explicit finite path and
proves its derivative after smearing in the physical Hilbert norm.
This does not by itself show that the formula is the transpose of a
geometric Weyl pullback or that the smear is covariant under the
physical conformal representation.
