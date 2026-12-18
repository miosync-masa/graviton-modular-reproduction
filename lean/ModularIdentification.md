# One-particle modular identification (§§3, 6)

`ModularIdentification.lean` isolates the remaining representation-theoretic
inputs. It does not formalize the standard helicity-two representation,
Tomita–Takesaki theory, or the unbounded functional calculus.

Let $U_s$ implement the positive diamond flow, and let
$M_t=\Delta_1^{it}$ on the one-particle sector. The manuscript's
[Hislop input](https://doi.org/10.1016/0003-4916(88)90044-9) gives
$M_t=U_{-2\pi t}$ after identifying the local net and transporting the
vacuum representation. Set $B=-\log(\Delta_1)/(2\pi)$.
On the known domain of $B$, the modular-time derivative is
$(-2\pi)iB$. This is only the forward spectral-calculus derivative:
`|(exp(it λ) - 1)/t| ≤ |λ|`, and the spectral measure of a domain vector
has a finite second moment. The converse is not required.

Lean changes time to obtain the $iB$ derivative for $U_s$. For $x$
in the local generator's domain and $y\in\operatorname{Dom}(B)$,
differentiate the constant inner product
$\langle U_s x,U_s y\rangle$. This gives $S\subset B^*=B$.
Closedness and self-adjoint maximality then give
$\overline{k_R|_{\mathcal T}}=\overline S=B$.
Second quantization on the vacuum Fock space gives
$-\log\Delta_{\mathcal D_R}=2\pi\,\mathrm d\Gamma(B)$; this is the
paper-level consequence, not a Lean theorem.

## Finite covariance and density supplied by the representation

The input `LocalDiamondFlow.cov` is an identity for each labelled real
local curvature smear, not just covariance of the regional algebras.
The local-net identification in §3 uses the two chiral rank-one Gram
kernels; the same chiral test correspondence must be used in the
finite action. At Fock level, labelled Weyl covariance implies the
one-particle identity by projecting the coherent vectors onto the
one-particle sector (or differentiating at zero Weyl amplitude).

For an ordinary Lebesgue smear, use the kernel transformation of
[Lledó, Theorem 4.6 and Remark 4.7(ii)](https://arxiv.org/pdf/math-ph/0006018#page=21)
under the compact **source-coordinate** integral of Definition 5.3.
Apply it to $n=4$ and the conjugate chirality. The source spin factor
has scalar weight $\Omega_s^3$. To identify the boundary value, the
input converges in the cone Hilbert norm by Lemma 5.2, so its unitary image
has a strong limit. On the compact source support there are no real
chart poles; for fixed cone momentum the transformed integrals converge
pointwise. Multiplication by the square root of the positive cone Gram
matrix realizes the quotient in L². An almost-everywhere convergent
subsequence of the strongly converging images identifies the two limits.

In terminal coordinates $q=F_s x$, the ordinary volume element adds
$\Omega_s(x)^{-4}$; the test coefficient is $\Omega_s(x)^{-1}=\Omega_{-s}(q)$, with test argument $F_{-s}q$. The inverse spin action
must also match the bilinear curvature transpose in
`FiniteWeylTranspose.lean`. In the arXiv preprint, do not read the
displayed coefficient in Theorem 5.5 as an ordinary destination-coordinate
Lebesgue test without doing this change of variables. Checking the full
transport of the chiral Gram and test conventions is separate from
the Lean closure comparison.
In particular, the phases in Lledó Eq. (27) and the physical Fourier smear
must be compared with the same convention for the action of translations.
Complex conjugation of a Fourier coefficient is not by itself a
complex-linear identification of the one-particle Hilbert spaces.

For the algebraic spin check, write the Hermitian coordinate as
`X = t I + x·σ`. The scalar blocks of the lifting matrix are
`(α, Rβ; β/R, α)`, where `α = cosh(s/2)` and `β = sinh(s/2)`.
Then `CX+D = Ω_s^(-1/2) L^(-1)` with
`L = (a I - v·σ)/sqrt(a²-|v|²)`, in the notation of the finite-flow code.
The determinant in the cocycle contributes one inverse power, and its
degree-four spinor representation contributes two, hence the inverse
adjoint has source weight `Ω_s³`. On a spin-one vector `w`, the Pauli
product gives
```text
L (w·σ) L⁻¹ = (((a²+|v|²)w - 2(v·w)v - 2ia(v×w))/(a²-|v|²))·σ.
```
Under `w ↦ (w·σ) ε` this is the action on symmetric two-spinors.
Taking its induced action on symmetric trace-free spin-two tensors
recovers the transpose mixing matrix in one chirality and its conjugate
in the other. This checks the algebraic factors without claiming the full
real-smeared Hilbert-space intertwiner.

As a normalization check, for a dilation with factor `λ > 0`, an
ordinary test `λᵃ f(q/λ)` contributes `λ^(a+4)` to its spacetime Fourier
transform. The spin-2 cone norm uses a weight of degree four against a
measure of degree two. Its squared norm scales by `λ^(2a+2)`, so the
isometric exponent for the Lebesgue test is `a = -1`, not `a = 3`.

Finally, cyclicity of the vacuum for the identified diamond algebra
implies that the local Weyl coherent vectors are total (products are
phases times a single Weyl operator). Their one-particle projections
are scalar multiples of the original local smears, so the complex span
of the real local smear vectors is dense. This is the representation
argument for `LocalDiamondFlow.dense`; Lean takes it as an input.
