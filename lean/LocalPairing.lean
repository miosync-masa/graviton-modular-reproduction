import FlowShortcut

/-! The null-test and complex-linear steps in the local generator pairing.
The covariance, slice computation and local field comparison are not
replaced by assumptions about the domain of the Fourier test operator. -/

noncomputable section

open Complex LinearPMap
open scoped ComplexConjugate Topology

namespace Graviton.LocalPairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Covariance carries a null test to a null test. Differentiating the
smeared test path requires no differentiability of the unitary acting on
an arbitrary annular Fourier vector. -/
theorem differentiated_null_test {Test EqTest : Type*}
    (V : Test → H) (Dtranspose : EqTest → Test)
    (T : ℝ → Test → Test) (U : ℝ → H →ₗ[ℂ] H)
    (dV : Test → H) (hnull : ∀ ψ, V (Dtranspose ψ) = 0)
    (hcov : ∀ s φ, V (T s φ) = U s (V φ))
    (hdiff : ∀ φ, HasDerivAt (fun s => V (T s φ)) (dV φ) 0)
    (ψ : EqTest) : dV (Dtranspose ψ) = 0 := by
  have hz : (fun s => V (T s (Dtranspose ψ))) = fun _ => (0 : H) := by
    funext s
    rw [hcov, hnull, _root_.map_zero]
  have h := hdiff (Dtranspose ψ)
  rw [hz] at h
  exact h.unique (hasDerivAt_const 0 (0 : H))

private theorem complex_pairing_at (S A : H →ₗ.[ℂ] H)
    (x : S.domain) (u : A.domain)
    (h : ∀ v : A.domain, (inner ℂ (I • S x) (v : H)).re =
      (inner ℂ (x : H) ((-I) • A v)).re) :
    inner ℂ (S x) (u : H) = inner ℂ (x : H) (A u) := by
  have him (v : A.domain) : (inner ℂ (S x) (v : H)).im =
      (inner ℂ (x : H) (A v)).im := by
    simpa [inner_smul_left, inner_smul_right, Complex.mul_re] using h v
  apply Complex.ext
  · simpa [LinearPMap.map_smul, inner_smul_right, Complex.mul_im] using him (I • u)
  · exact him u


/-- With Lean's convention (linear in the second slot), the signs (iS)
and (-iA) give equality of imaginary parts first. Testing also against
(iu) recovers the real parts, with no complexification of the real
curvature smears required at this step. -/
theorem formalAdjoint_of_real_flow_pairing (S A : H →ₗ.[ℂ] H)
    (h : ∀ x : S.domain, ∀ u : A.domain,
      (inner ℂ (I • S x) (u : H)).re =
        (inner ℂ (x : H) ((-I) • A u)).re) :
    S.IsFormalAdjoint A := by
  intro x u
  exact complex_pairing_at S A x u (h x)

#print axioms differentiated_null_test
#print axioms formalAdjoint_of_real_flow_pairing

/-- It suffices to prove the real identity on the physical smear
generators. Their complex span may contain vectors with no single real
test representative. -/
theorem formalAdjoint_of_real_pairing_on_generators (S A : H →ₗ.[ℂ] H)
    (D : Set S.domain) (hspan : Submodule.span ℂ D = ⊤)
    (h : ∀ x ∈ D, ∀ u : A.domain,
      (inner ℂ (I • S x) (u : H)).re =
        (inner ℂ (x : H) ((-I) • A u)).re) :
    S.IsFormalAdjoint A := by
  intro x u
  have hx : x ∈ Submodule.span ℂ D := hspan.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact complex_pairing_at S A x u (h x hx)
  | zero => simp [LinearPMap.map_zero]
  | add x y hx hy hpx hpy =>
    simp only [LinearPMap.map_add, Submodule.coe_add, inner_add_left, hpx, hpy]
  | smul c x hx hpx =>
    simp only [LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left, hpx]

#print axioms formalAdjoint_of_real_pairing_on_generators

end Graviton.LocalPairing
