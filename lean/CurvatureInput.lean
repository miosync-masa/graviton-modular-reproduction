import CurvatureSpacetimeIntegral

/-! The actual symmetric spacetime curvature smears belong to the TT L²
space and admit graph approximation by annular Fourier tests. -/

noncomputable section

open scoped Topology ContDiff ENNReal
open Filter Set MeasureTheory Graviton.Axis Complex

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 1000000

/-- Pointwise transverse, trace-free, symmetric Fourier tensor. -/
structure FiberTT (n : Vec ℂ) (S : Tensor ℂ) : Prop where
  symm : ∀ i j, S i j = S j i
  transv : ∀ i, row S n i = 0
  trace : tr S = 0

theorem FiberTT.project_eq {n : Vec ℂ} {S : Tensor ℂ} (h : FiberTT n S) :
    project n S = S := by
  funext i j
  apply project_fixes n S h.transv _ h.trace
  intro a
  simpa only [col, row, dot, sum3, h.symm x a, h.symm y a, h.symm z a] using h.transv a

private theorem fiberTT_project (n : Vec ℂ) (S : Tensor ℂ) (hn : dot n n = 1)
    (hS : ∀ i j, S i j = S j i) : FiberTT n (project n S) :=
  ⟨project_symmetric n S hS, project_transverse n S hn, project_trace n S hn⟩

private theorem FiberTT.add {n : Vec ℂ} {S T : Tensor ℂ}
    (hS : FiberTT n S) (hT : FiberTT n T) : FiberTT n (S + T) where
  symm i j := congrArg₂ (· + ·) (hS.symm i j) (hT.symm i j)
  transv i := by
    have a := hS.transv i
    have b := hT.transv i
    simp only [row, dot, sum3, Pi.add_apply] at *
    linear_combination a + b
  trace := by
    have a := hS.trace
    have b := hT.trace
    simp only [tr, sum3, Pi.add_apply] at *
    linear_combination a + b

private theorem FiberTT.smul {n : Vec ℂ} {S : Tensor ℂ}
    (h : FiberTT n S) (c : ℂ) : FiberTT n (c • S) where
  symm i j := congrArg (c * ·) (h.symm i j)
  transv i := by
    have a := h.transv i
    simp only [row, dot, sum3, Pi.smul_apply, smul_eq_mul] at *
    linear_combination c * a
  trace := by
    have a := h.trace
    simp only [tr, sum3, Pi.smul_apply, smul_eq_mul] at *
    linear_combination c * a

/-- In a TT fiber, the single-index Fourier curl is itself symmetric,
transverse and trace-free. No choice of polarization frame is needed. -/
theorem FiberTT.unitCurl {n : Vec ℂ} {S : Tensor ℂ} (h : FiberTT n S) :
    FiberTT n (Graviton.SchwartzFourier.unitCurl n S) := by
  have syx := h.symm y x
  have szx := h.symm z x
  have szy := h.symm z y
  have rx := h.transv x
  have ry := h.transv y
  have rz := h.transv z
  have trS := h.trace
  simp only [row, dot, tr, sum3, syx, szx, szy] at rx ry rz trS
  have c (i j : Axis) : Graviton.SchwartzFourier.unitCurl n S i j =
      I * sum3 (fun a => sum3 (fun b => eps i a b * n a * S b j)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;>
      simp only [c, sum3, eps, syx, szx, szy, zero_mul, one_mul, neg_mul,
        zero_add, add_zero] <;>
      first
      | ring1
      | linear_combination I * (n z * trS - rz)
      | linear_combination -I * (n z * trS - rz)
      | linear_combination I * (n y * trS - ry)
      | linear_combination -I * (n y * trS - ry)
      | linear_combination I * (n x * trS - rx)
      | linear_combination -I * (n x * trS - rx)
  · intro i
    cases i <;>
      simp only [row, dot, c, sum3, eps, syx, szx, szy,
        zero_mul, one_mul, neg_mul, zero_add, add_zero]
    · linear_combination I * (n y * rz - n z * ry)
    · linear_combination I * (n z * rx - n x * rz)
    · linear_combination I * (n x * ry - n y * rx)
  · simp only [tr, c, sum3, eps, syx, szx, szy, zero_mul, one_mul, neg_mul,
      zero_add, add_zero]
    ring

abbrev SymmetricTests (F : SpacetimeTensor) : Prop := ∀ i j, F i j = F j i

theorem curvatureCone_fiberTT (E B : SpacetimeTensor) (hE : SymmetricTests E)
    (hB : SymmetricTests B) (ξ : Space) :
    FiberTT (unitDirection ξ) (curvatureConeProfile E B ξ) := by
  by_cases hz : ξ = 0
  · subst ξ
    have hp : powerSymbol (3 / 2) 0 = 0 := by
      simp [powerSymbol, kNorm, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [curvatureConeProfile, hp, zero_smul]
    exact ⟨fun _ _ => rfl, fun i => by simp [row, dot, sum3], by simp [tr, sum3]⟩
  · let n := unitDirection ξ
    have hn : dot n n = 1 := unitDirection_unit ξ hz
    have he := fiberTT_project n (fun a b => onCone (E a b) ξ) hn
      (fun a b => congrArg (fun S => onCone S ξ) (hE a b))
    have hb := fiberTT_project n (fun a b => onCone (B a b) ξ) hn
      (fun a b => congrArg (fun S => onCone S ξ) (hB a b))
    exact (he.add (hb.unitCurl.smul I)).smul (powerSymbol (3 / 2) ξ)


private theorem coneProfile_measurable (E B : SpacetimeTensor) (i j : Axis) :
    AEStronglyMeasurable (fun ξ => curvatureConeProfile E B ξ i j) volume := by
  let F := fun ξ => curvatureConeProfile E B ξ i j
  have hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ :=
    fun _ hξ => curvatureConeProfile_smoothAt E B i j hξ
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ξ => ft (truncateFourier F hF n).val ξ)
    (fun n => (ft (truncateFourier F hF n).val).continuous.aestronglyMeasurable)
  filter_upwards [curvature_origin_null] with ξ hξ
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [annularCutoff_eventually_one hξ] with n hn
  rw [ft_truncateFourier, hn.eq_of_nhds, one_mul]

/-- Derive L² membership from the already established weighted endpoint
bounds, using the fixed-point identity to undo the inner half-power. -/
theorem curvatureCone_memLp (E B : SpacetimeTensor) (hE : SymmetricTests E)
    (hB : SymmetricTests B) (i j : Axis) :
    MemLp (fun ξ => curvatureConeProfile E B ξ i j) 2 volume := by
  obtain ⟨A, hA, hNear, hFar⟩ := curvatureCone_endpoint_jets E B i j
  let F := curvatureConeProfile E B
  let K := Real.sqrt (2 * Real.pi)
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  apply (fourierDecay_L2.const_mul (4 * K * A)).mono' (coneProfile_measurable E B i j)
  filter_upwards [curvature_origin_null] with ξ hξ
  have hW : weightedProfile F ξ i j = powerSymbol (-1 / 2) ξ * F ξ i j := by
    let L := angularE (unitDirection ξ)
    change L (powerSymbol (-1 / 2) ξ • F ξ) i j = _
    rw [map_smul]
    change powerSymbol (-1 / 2) ξ * project (unitDirection ξ) (F ξ) i j = _
    rw [(curvatureCone_fiberTT E B hE hB ξ).project_eq]
  have hnorm : ‖F ξ i j‖ = K * (Real.sqrt ‖ξ‖ * ‖weightedProfile F ξ i j‖) := by
    rw [hW, norm_mul, ← mul_assoc (Real.sqrt ‖ξ‖), mul_comm (Real.sqrt ‖ξ‖),
      halfPower_norm_sqrt hξ]
    change _ = K * (K⁻¹ * ‖F ξ i j‖)
    rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  let r := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.mpr hξ
  have hs : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hs2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  change ‖F ξ i j‖ ≤ (4 * K * A) * (1 / (1 + r)^2)
  rw [hnorm]
  by_cases h : r ≤ 1
  · have hW' : ‖weightedProfile F ξ i j‖ ≤ A :=
      (hNear ξ hξ h).1.trans (by nlinarith [mul_nonneg hA (sub_nonneg.mpr h)])
    have hS : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    have hh : Real.sqrt r * ‖weightedProfile F ξ i j‖ ≤ A := by
      simpa using mul_le_mul hS hW' (norm_nonneg _) (zero_le_one' ℝ)
    have hd : (1 + r)^2 ≤ 4 := by nlinarith
    calc
      _ ≤ K * A := mul_le_mul_of_nonneg_left hh hK.le
      _ ≤ _ := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ K * A by positivity)]
  · have h' : 1 ≤ r := le_of_lt (lt_of_not_ge h)
    have hS : Real.sqrt r ≤ r^2 := by
      have h₁ : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt h'
      have h₂ := mul_le_mul_of_nonneg_right h₁ hs
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h')]
    have hh : Real.sqrt r * ‖weightedProfile F ξ i j‖ ≤ A / r^2 :=
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _)).trans (hFar ξ h').2.1
    have hd : (1 + r)^2 ≤ 4 * r^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 3 * r + 1 by positivity)]
    calc
      _ ≤ K * (A / r^2) := mul_le_mul_of_nonneg_left hh hK.le
      _ ≤ _ := by
        rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ K * A by positivity)]

theorem timeSmearing_fiberTT (E B : SpacetimeTensor) (hE : SymmetricTests E)
    (hB : SymmetricTests B) (ξ : Space) :
    FiberTT (unitDirection ξ) (timeSmearedCurvature E B ξ) := by
  rw [timeSmearing_eq_curvatureConeProfile]
  exact curvatureCone_fiberTT _ _ (fun a b => congrArg spacetimeFourier (hE a b))
    (fun a b => congrArg spacetimeFourier (hB a b)) ξ

theorem timeSmearing_memLp (E B : SpacetimeTensor) (hE : SymmetricTests E)
    (hB : SymmetricTests B) (i j : Axis) :
    MemLp (fun ξ => timeSmearedCurvature E B ξ i j) 2 volume := by
  simp only [timeSmearing_eq_curvatureConeProfile]
  exact curvatureCone_memLp _ _ (fun a b => congrArg spacetimeFourier (hE a b))
    (fun a b => congrArg spacetimeFourier (hB a b)) i j

/-- Actual graph approximation with only symmetry of the spacetime
component tests required; TT and L² are conclusions, not assumptions. -/
theorem symmetricTimeSmearing_graph_approx (R : ℝ) (hR : R ≠ 0) (E B : SpacetimeTensor)
    (hE : SymmetricTests E) (hB : SymmetricTests B) :
    ∃ (T : ℕ → CoreTensor)
        (hY : ∀ i j, MemLp (fun ξ => kFourierExpr R (timeSmearedCurvature E B) ξ i j) 2 volume),
      (∀ n, TT (pack (T n)).val) ∧
      Tendsto (fun n => (coreFourierL2 (T n), coreFourierL2 (kCore R hR (T n)))) atTop
        (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
          (timeSmearing_memLp E B hE hB i j).toLp (fun ξ => timeSmearedCurvature E B ξ i j))),
          WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hY i j).toLp (fun ξ =>
            kFourierExpr R (timeSmearedCurvature E B) ξ i j))))) :=
  timeSmearing_graph_approx R hR E B (timeSmearing_memLp E B hE hB)
    (fun ξ => (timeSmearing_fiberTT E B hE hB ξ).symm)
    (fun ξ i j => congrFun (congrFun (timeSmearing_fiberTT E B hE hB ξ).project_eq i) j)

#print axioms FiberTT.unitCurl
#print axioms timeSmearing_fiberTT
#print axioms timeSmearing_memLp
#print axioms symmetricTimeSmearing_graph_approx

end Graviton.SchwartzFourier
