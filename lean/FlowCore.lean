import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Zero deficiency from an invariant flow

`D` is a dense subspace of a complex Hilbert space and `A : D → H` is linear. Suppose a family of
norm-bounded maps `U s` preserves `D`, starts at the identity, and satisfies
`d/ds U s v = i A (U s v)` on `D`. Then both deficiency spaces of `A` vanish.
No spectral theorem, no Stone theorem and no limit-point analysis is used.
-/

open Filter Topology Complex
open scoped InnerProductSpace ComplexConjugate

namespace Graviton.FlowCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded solution of `f' = -σ f` on the whole line, `σ ≠ 0` real, vanishes at zero. -/
theorem bounded_exp_zero {f : ℝ → ℂ} {σ B : ℝ} (hσ : σ ≠ 0)
    (hf : ∀ s, HasDerivAt f (-(σ : ℂ) * f s) s) (hB : ∀ s, ‖f s‖ ≤ B) : f 0 = 0 := by
  have he (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((σ : ℂ) * t)) (Complex.exp ((σ : ℂ) * s) * σ) s := by
    have h := ((hasDerivAt_id s).ofReal_comp.const_mul (σ : ℂ)).cexp
    simpa using h
  have hg (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((σ : ℂ) * t) * f t) 0 s := by
    convert (he s).mul (hf s) using 1
    ring
  have hc (s : ℝ) : Complex.exp ((σ : ℂ) * s) * f s = f 0 := by
    have := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) s 0
    simpa using this
  have hn (s : ℝ) : ‖f 0‖ ≤ Real.exp (σ * s) * B := by
    rw [← hc s, norm_mul]
    have : ‖Complex.exp ((σ : ℂ) * s)‖ = Real.exp (σ * s) := by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hB s) (Real.exp_pos _).le
  have hl : Tendsto (fun t : ℝ => Real.exp (σ * (-t / σ)) * B) atTop (𝓝 0) := by
    have h1 : (fun t : ℝ => Real.exp (σ * (-t / σ)) * B) = fun t => Real.exp (-t) * B := by
      funext t; congr 2; field_simp
    rw [h1]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B)
  have := ge_of_tendsto' hl (fun t => hn (-t / σ))
  exact norm_le_zero_iff.mp this

/-- If `w` satisfies the deficiency equation weakly on the flow-invariant dense `D`, then `w = 0`. -/
theorem deficiency_zero (D : Submodule ℂ H) (hD : Dense (D : Set H)) (A : D →ₗ[ℂ] H)
    (U : ℝ → D → D) (hU0 : ∀ v, U 0 v = v) (hUn : ∀ s v, ‖(U s v : H)‖ ≤ ‖(v : H)‖)
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • A (U s v)) s)
    {σ : ℝ} (hσ : σ ≠ 0) (w : H) (hw : ∀ v : D, ⟪w, A v⟫_ℂ = (σ : ℂ) * I * ⟪w, (v : H)⟫_ℂ) :
    w = 0 := by
  have hz (v : D) : ⟪w, (v : H)⟫_ℂ = 0 := by
    have h := bounded_exp_zero (f := fun s => ⟪w, (U s v : H)⟫_ℂ) (B := ‖w‖ * ‖(v : H)‖) hσ
      (fun s => by
        have h := ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hU v s)
        have e : ((innerSL ℂ w).restrictScalars ℝ) (I • A (U s v)) =
            -(σ : ℂ) * ⟪w, (U s v : H)⟫_ℂ := by
          change ⟪w, I • A (U s v)⟫_ℂ = _
          rw [inner_smul_right, hw]
          linear_combination (σ : ℂ) * ⟪w, (U s v : H)⟫_ℂ * I_mul_I
        rw [e] at h
        exact h)
      (fun s => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hUn s v) (norm_nonneg _)))
    simpa [hU0] using h
  exact hD.eq_zero_of_inner_left hz

#print axioms deficiency_zero

end Graviton.FlowCore
