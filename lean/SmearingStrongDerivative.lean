import PhysicalFourierSpace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A pointwise Fourier remainder majorant that suffices for the
strong derivative on the realized one-particle Hilbert space. -/

noncomputable section
open scoped Topology ENNReal NNReal
open Filter Set MeasureTheory

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 700000

private theorem norm_lp_le_mul_majorant {u : Lp ℂ 2 (volume : Measure Space)}
    {M : Space → ℝ} (hM : MemLp M 2 volume) (c : ℝ≥0)
    (h : ∀ᵐ ξ ∂(volume : Measure Space), ‖u ξ‖ ≤ (c : ℝ) * ‖M ξ‖) :
    ‖u‖ ≤ (c : ℝ) * (eLpNorm M 2 volume).toReal := by
  rw [Lp.norm_def]
  have hb := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul h (p := (2 : ℝ≥0∞))
  have ht : (c : ℝ≥0∞) * eLpNorm M 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hM.eLpNorm_ne_top
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono ht hb

private theorem tensorLp_tendsto_slope {L : Filter ℝ}
    {f : ℝ → FourierTensorL2} {g : FourierTensorL2}
    (h : ∀ i j, Tendsto (fun s => (f s).ofLp i |>.ofLp j) L (𝓝 ((g.ofLp i).ofLp j))) :
    Tendsto f L (𝓝 g) := by
  have ht := (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun i => (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (h i))))
  simpa using ht

/-- A componentwise L² majorant for the Fourier Taylor error implies
the Hilbert-space derivative. The hypothesis is an a.e. bound on
ordinary functions, not a Hilbert convergence or derivative hypothesis. -/
theorem physicalCurve_hasDerivAt_zero_of_majorant
    (v : ℝ → PhysicalFourierSpace) (dv : PhysicalFourierSpace)
    (M : Graviton.Axis → Graviton.Axis → Space → ℝ)
    (hM : ∀ i j, MemLp (M i j) 2 volume)
    (ε : ℝ → ℝ≥0) (hε : Tendsto (fun s => (ε s : ℝ)) (𝓝[≠] 0) (𝓝 0))
    (hrem : ∀ i j, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᵐ ξ ∂(volume : Measure Space),
      ‖(((physicalFourierEmbed (v s)).ofLp i).ofLp j) ξ -
        (((physicalFourierEmbed (v 0)).ofLp i).ofLp j) ξ -
        s • (((physicalFourierEmbed dv).ofLp i).ofLp j) ξ‖ ≤
        |s| * (ε s : ℝ) * ‖M i j ξ‖) :
    HasDerivAt v dv 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  apply tendsto_subtype_rng.mpr
  let V (s : ℝ) : FourierTensorL2 := physicalFourierEmbed (v s)
  let D : FourierTensorL2 := physicalFourierEmbed dv
  change Tendsto (fun s : ℝ => s⁻¹ • (V s - V 0)) (𝓝[≠] 0) (𝓝 D)
  apply tensorLp_tendsto_slope
  intro i j
  let F (s : ℝ) := ((V s).ofLp i).ofLp j
  let d := (D.ofLp i).ofLp j
  change Tendsto (fun s : ℝ => s⁻¹ • (F s - F 0)) (𝓝[≠] 0) (𝓝 d)
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => (ε s : ℝ) * (eLpNorm (M i j) 2 volume).toReal)
      (𝓝[≠] 0) (𝓝 0) := by simpa using hε.mul_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hrem i j, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
  rw [dist_eq_norm]
  have hscaled : ∀ᵐ ξ ∂(volume : Measure Space),
      ‖((s⁻¹ • (F s - F 0) - d) : Lp ℂ 2 volume) ξ‖ ≤ (ε s : ℝ) * ‖M i j ξ‖ := by
    filter_upwards [hs, Lp.coeFn_sub (s⁻¹ • (F s - F 0)) d,
      Lp.coeFn_smul s⁻¹ (F s - F 0), Lp.coeFn_sub (F s) (F 0)] with ξ hξ h₁ h₂ h₃
    have he : s⁻¹ • ((F s) ξ - (F 0) ξ) - d ξ =
        s⁻¹ • ((F s) ξ - (F 0) ξ - s • d ξ) := by
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, he, norm_smul, Real.norm_eq_abs,
      abs_inv]
    calc
      _ ≤ |s|⁻¹ * (|s| * (ε s : ℝ) * ‖M i j ξ‖) :=
        mul_le_mul_of_nonneg_left hξ (inv_nonneg.mpr (abs_nonneg s))
      _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs0), one_mul]
  exact norm_lp_le_mul_majorant (hM i j) (ε s) hscaled

/-- The criterion for the actual curvature smearing. A common L²
majorant of the cone-profile error is enough, without invoking an
abstract differentiability of the smearing map. -/
theorem physicalSmearing_hasDerivAt_zero_of_cone_majorant {U : Set SpacetimeFrequency}
    (T : ℝ → LocalTestPair U) (dT : LocalTestPair U)
    (M : Graviton.Axis → Graviton.Axis → Space → ℝ)
    (hM : ∀ i j, MemLp (M i j) 2 volume)
    (ε : ℝ → ℝ≥0) (hε : Tendsto (fun s => (ε s : ℝ)) (𝓝[≠] 0) (𝓝 0))
    (hrem : ∀ i j, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᵐ ξ ∂(volume : Measure Space),
      ‖timeSmearedCurvature (T s).e (T s).b ξ i j -
        timeSmearedCurvature (T 0).e (T 0).b ξ i j -
        s • timeSmearedCurvature dT.e dT.b ξ i j‖ ≤
        |s| * (ε s : ℝ) * ‖M i j ξ‖) :
    HasDerivAt (fun s => physicalSmearing (T s).e (T s).b (T s).symE (T s).symB)
      (physicalSmearing dT.e dT.b dT.symE dT.symB) 0 := by
  apply physicalCurve_hasDerivAt_zero_of_majorant _ _ M hM ε hε
  intro i j
  filter_upwards [hrem i j] with s hs
  filter_upwards [hs, (timeSmearing_memLp _ _ (T s).symE (T s).symB i j).coeFn_toLp,
    (timeSmearing_memLp _ _ (T 0).symE (T 0).symB i j).coeFn_toLp,
    (timeSmearing_memLp _ _ dT.symE dT.symB i j).coeFn_toLp] with ξ hr h₁ h₂ h₃
  change ‖((timeSmearing_memLp _ _ (T s).symE (T s).symB i j).toLp _) ξ -
    ((timeSmearing_memLp _ _ (T 0).symE (T 0).symB i j).toLp _) ξ -
    s • ((timeSmearing_memLp _ _ dT.symE dT.symB i j).toLp _) ξ‖ ≤ _
  rw [h₁,h₂,h₃]
  exact hr

#print axioms physicalSmearing_hasDerivAt_zero_of_cone_majorant


/-- The actual spacetime Fourier transform has the expected L¹-to-
pointwise bound, with unit modulus in both phase factors. -/
theorem coneTest_norm_le_integral (f : SpacetimeSchwartz) (ξ : Space) :
    ‖coneTest f ξ‖ ≤ ∫ w, ‖f w‖ := by
  change ‖spacetimeFourier f (-‖ξ‖, ξ)‖ ≤ _
  rw [spacetimeFourier_product]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with w
  simp [norm_temporalPhase, norm_spatialPhase]

/-- The low-frequency estimate uses the test itself, while the
high-frequency estimate can use its fourth time derivative. No
angular chart or spatial boundary integral is needed. -/
theorem coneTest_norm_le_integral_time4 (f : SpacetimeSchwartz) (ξ : Space) :
    kNorm ξ ^ 4 * ‖coneTest f ξ‖ ≤ ∫ w, ‖testTime (testTime (testTime (testTime f))) w‖ := by
  have h := coneTest_norm_le_integral (testTime (testTime (testTime (testTime f)))) ξ
  simp only [coneTest_time, norm_mul, norm_neg] at h
  have hk : ‖conePhase ξ‖ = kNorm ξ := by
    have hh : 0 ≤ kNorm ξ := by unfold kNorm; positivity
    simp [conePhase, abs_of_nonneg hh]
  rw [hk] at h
  rwa [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc, mul_assoc]

#print axioms coneTest_norm_le_integral_time4


def coneL1Control (f : SpacetimeSchwartz) : ℝ :=
  (∫ w, ‖f w‖) + ∫ w, ‖testTime (testTime (testTime (testTime f))) w‖

/-- Four derivatives suffice to control the scalar weighted cone
restriction by a fixed square-integrable decay envelope. -/
theorem weightedConeTest_le_fourierDecay (f : SpacetimeSchwartz) (ξ : Space) :
    ‖powerSymbol (3/2) ξ * coneTest f ξ‖ ≤ 4 * coneL1Control f * fourierDecay ξ := by
  let k := kNorm ξ
  let r := ‖ξ‖
  have hr : 0 ≤ r := norm_nonneg _
  have hk : 0 ≤ k := by dsimp [k, kNorm]; positivity
  have hrk : r ≤ k := by
    dsimp [k, r, kNorm]
    nlinarith [Real.two_le_pi, mul_nonneg (show 0 ≤ 2 * Real.pi - 1 by linarith [Real.two_le_pi]) (norm_nonneg ξ)]
  have h0 : ‖coneTest f ξ‖ ≤ coneL1Control f :=
    (coneTest_norm_le_integral f ξ).trans (le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _))
  have h4 : k ^ 4 * ‖coneTest f ξ‖ ≤ coneL1Control f :=
    (coneTest_norm_le_integral_time4 f ξ).trans (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _))
  have hP : ‖powerSymbol (3/2) ξ‖ = k ^ (3/2 : ℝ) := by
    rw [powerSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hk _)]
  rw [norm_mul, hP]
  change k ^ (3/2 : ℝ) * ‖coneTest f ξ‖ ≤ 4 * coneL1Control f * (1/(1+r)^2)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  by_cases hsmall : k ≤ 1
  · have hpow : k ^ (3/2 : ℝ) ≤ 1 := Real.rpow_le_one hk hsmall (by norm_num)
    have hs : (1+r)^2 ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 3 + r by linarith)]
    calc
      _ ≤ ‖coneTest f ξ‖ * 4 :=
        mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hpow)) hs (by positivity) (norm_nonneg _)
      _ ≤ _ := by linarith
  · have hl : 1 ≤ k := le_of_not_ge hsmall
    have hpow : k ^ (3/2 : ℝ) ≤ k^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hs : (1+r)^2 ≤ 4 * k^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*k-(1+r) by linarith) (show 0 ≤ 2*k+(1+r) by linarith)]
    calc
      _ ≤ k^2 * ‖coneTest f ξ‖ * (4*k^2) := by gcongr
      _ = 4 * (k^4 * ‖coneTest f ξ‖) := by ring
      _ ≤ _ := by linarith

#print axioms weightedConeTest_le_fourierDecay


open Graviton.Axis Complex

private theorem norm_sum3_le (f : Axis → ℂ) (C : ℝ)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖sum3 f‖ ≤ 3*C := by
  unfold sum3
  calc
    _ ≤ ‖f x + f y‖ + ‖f z‖ := norm_add_le _ _
    _ ≤ (‖f x‖ + ‖f y‖) + ‖f z‖ := add_le_add_right (norm_add_le _ _) _
    _ ≤ _ := by linarith [h x,h y,h z]

private theorem norm_project_le (n : Vec ℂ) (hn : ∀ i, ‖n i‖ ≤ 1) (S : Tensor ℂ)
    (C : ℝ) (hS : ∀ i j, ‖S i j‖ ≤ C) (i j : Axis) :
    ‖project n S i j‖ ≤ 28*C := by
  have hp (z w : ℂ) (D : ℝ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ D) :
      ‖z*w‖ ≤ D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hw
  have hd (a b : Axis) : ‖(delta a b : ℂ)‖ ≤ 1 := by
    cases a <;> cases b <;> simp [delta]
  have hc (j : Axis) : ‖col S n j‖ ≤ 3*C := by
    apply norm_sum3_le
    intro a
    rw [mul_comm]
    exact hp _ _ _ (hn a) (hS a j)
  have hr (i : Axis) : ‖row S n i‖ ≤ 3*C := by
    apply norm_sum3_le
    intro a
    rw [mul_comm]
    exact hp _ _ _ (hn a) (hS i a)
  have hs : ‖scalar S n‖ ≤ 9*C := by
    have h := norm_sum3_le (fun a => n a * row S n a) (3*C) (fun a => hp _ _ _ (hn a) (hr a))
    exact h.trans_eq (by ring)
  have htr : ‖tr S‖ ≤ 3*C := norm_sum3_le _ _ (fun a => hS a a)
  have h₁ := hp _ _ _ (hn i) (hc j)
  have h₂ : ‖row S n i * n j‖ ≤ 3*C := by rw [mul_comm]; exact hp _ _ _ (hn j) (hr i)
  have h₃ : ‖n i * n j * scalar S n‖ ≤ 9*C := hp _ _ _ (hp _ _ _ (hn i) (hn j)) hs
  have h₄ : ‖(delta i j - n i*n j)*(tr S - scalar S n)/2‖ ≤ 12*C := by
    have ha : ‖delta i j - n i*n j‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hd i j, hp _ _ _ (hn i) (hn j)])
    have hb : ‖tr S - scalar S n‖ ≤ 12*C := (norm_sub_le _ _).trans (by linarith)
    rw [norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num : 0 < (2:ℝ))]
    nlinarith [mul_le_mul ha hb (norm_nonneg _) (by norm_num : 0 ≤ (2:ℝ))]
  unfold project
  calc
    _ ≤ ‖S i j - n i * col S n j - row S n i * n j + n i*n j*scalar S n‖ +
      ‖(delta i j - n i*n j)*(tr S - scalar S n)/2‖ := norm_sub_le _ _
    _ ≤ _ := by
      have ha := norm_sub_le (S i j) (n i * col S n j)
      have hb := norm_sub_le (S i j - n i * col S n j) (row S n i * n j)
      have hc := norm_add_le (S i j - n i * col S n j - row S n i * n j) (n i*n j*scalar S n)
      linarith [hS i j]

private theorem norm_angularRotation_le (n : Vec ℂ) (hn : ∀ i, ‖n i‖ ≤ 1) (S : Tensor ℂ)
    (C : ℝ) (hS : ∀ i j, ‖S i j‖ ≤ C) (i j : Axis) :
    ‖angularRotation n S i j‖ ≤ 9*C := by
  rw [angularRotation_apply]
  have h (a b : Axis) : ‖eps i a b * n a * S b j‖ ≤ C := by
    have hh : ‖(eps i a b : ℂ)‖ ≤ 1 := by cases i <;> cases a <;> cases b <;> simp [eps]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖n a‖ * ‖S b j‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hh) (norm_nonneg _)
      _ ≤ _ := (mul_le_of_le_one_left (norm_nonneg _) (hn a)).trans (hS b j)
  exact (norm_sum3_le _ _ (fun a => norm_sum3_le _ _ (h a))).trans_eq (by ring)

private theorem norm_unitDirection_le (ξ : Space) (a : Axis) : ‖unitDirection ξ a‖ ≤ 1 := by
  by_cases hz : ξ = 0
  · subst ξ
    simp [unitDirection]
  have hp := norm_pos_iff.mpr hz
  rw [unitDirection, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg ξ), div_le_iff₀ hp, one_mul]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ (index a)

theorem coneProfile_le_fourierDecay (E B : SpacetimeTensor) (C : ℝ)
    (hE : ∀ i j, coneL1Control (E i j) ≤ C)
    (hB : ∀ i j, coneL1Control (B i j) ≤ C) (ξ : Space) (i j : Axis) :
    ‖timeSmearedCurvature E B ξ i j‖ ≤ 1120 * C * fourierDecay ξ := by
  rw [timeSmearing_eq_curvatureConeProfile]
  let n := unitDirection ξ
  let p := powerSymbol (3/2) ξ
  let X := fun a b => p * coneTest (E a b) ξ
  let Y := fun a b => p * coneTest (B a b) ξ
  have hw : 0 ≤ fourierDecay ξ := by unfold fourierDecay; positivity
  have hx (a b : Axis) : ‖X a b‖ ≤ 4*C*fourierDecay ξ :=
    (weightedConeTest_le_fourierDecay (E a b) ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE a b) (by norm_num)) hw)
  have hy (a b : Axis) : ‖Y a b‖ ≤ 4*C*fourierDecay ξ :=
    (weightedConeTest_le_fourierDecay (B a b) ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB a b) (by norm_num)) hw)
  let A := fun a b => coneTest (E a b) ξ
  let B' := fun a b => coneTest (B a b) ξ
  change ‖(p • (angularE n A + angularB n B')) i j‖ ≤ _
  have he : p • angularE n A = angularE n X := (map_smul (angularE n) p A).symm
  have hb : p • angularB n B' = angularB n Y := (map_smul (angularB n) p B').symm
  rw [smul_add, he, hb, angularB_eq_neg_rotation]
  change ‖project n X i j - angularRotation n (project n Y) i j‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  have h₁ := norm_project_le n (norm_unitDirection_le ξ) X _ hx i j
  have h₂ := norm_angularRotation_le n (norm_unitDirection_le ξ) (project n Y) _
    (norm_project_le n (norm_unitDirection_le ξ) Y _ hy) i j
  linarith

#print axioms coneProfile_le_fourierDecay


private def toConeLinear (ξ : Space) : SpacetimeTensor →ₗ[ℂ] Tensor ℂ where
  toFun P := fun i j => coneTestLinear ξ (P i j)
  map_add' P Q := funext fun i => funext fun j => map_add (coneTestLinear ξ) (P i j) (Q i j)
  map_smul' c P := funext fun i => funext fun j => map_smul (coneTestLinear ξ) c (P i j)

private def coneFormulaLinear (ξ : Space) : SpacetimeTensor × SpacetimeTensor →ₗ[ℂ] Tensor ℂ :=
  powerSymbol (3/2) ξ •
    (((angularE (unitDirection ξ)).comp (toConeLinear ξ)).coprod
      ((angularB (unitDirection ξ)).comp (toConeLinear ξ)))

private theorem coneFormulaLinear_apply (ξ : Space) (P : SpacetimeTensor × SpacetimeTensor) :
    coneFormulaLinear ξ P = timeSmearedCurvature P.1 P.2 ξ := by
  rw [timeSmearing_eq_curvatureConeProfile]
  rfl

def coneSmearLinear (ξ : Space) : SpacetimeTensor × SpacetimeTensor →ₗ[ℂ] Tensor ℂ where
  toFun P := timeSmearedCurvature P.1 P.2 ξ
  map_add' P Q := by simpa only [coneFormulaLinear_apply] using map_add (coneFormulaLinear ξ) P Q
  map_smul' c P := by simpa only [coneFormulaLinear_apply] using map_smul (coneFormulaLinear ξ) c P

/-- For the actual spacetime smearing it is sufficient to control the
L¹ Taylor error and that of its fourth time derivative. The finite
test path's smooth compact-support estimates can be supplied here. -/
theorem physicalSmearing_hasDerivAt_zero_of_test_L1 {U : Set SpacetimeFrequency}
    (T : ℝ → LocalTestPair U) (dT : LocalTestPair U)
    (ε : ℝ → ℝ≥0) (hε : Tendsto (fun s => (ε s : ℝ)) (𝓝[≠] 0) (𝓝 0))
    (hrem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ i j,
      coneL1Control (((T s).e - (T 0).e - (s : ℂ) • dT.e) i j) ≤ |s| * (ε s : ℝ) ∧
      coneL1Control (((T s).b - (T 0).b - (s : ℂ) • dT.b) i j) ≤ |s| * (ε s : ℝ)) :
    HasDerivAt (fun s => physicalSmearing (T s).e (T s).b (T s).symE (T s).symB)
      (physicalSmearing dT.e dT.b dT.symE dT.symB) 0 := by
  let M := fun (_ _ : Axis) (ξ : Space) => 1120 * fourierDecay ξ
  apply physicalSmearing_hasDerivAt_zero_of_cone_majorant T dT M
    (fun _ _ => fourierDecay_L2.const_mul (1120 : ℝ)) ε hε
  intro i j
  filter_upwards [hrem] with s hs
  filter_upwards with ξ
  let P : SpacetimeTensor × SpacetimeTensor := ((T s).e,(T s).b)
  let Q : SpacetimeTensor × SpacetimeTensor := ((T 0).e,(T 0).b)
  let D : SpacetimeTensor × SpacetimeTensor := (dT.e,dT.b)
  let X := P - Q - (s : ℂ) • D
  have hX : coneSmearLinear ξ X = coneSmearLinear ξ P - coneSmearLinear ξ Q -
      (s : ℂ) • coneSmearLinear ξ D := by simp [X]
  have hh := coneProfile_le_fourierDecay X.1 X.2 (|s| * (ε s : ℝ))
    (fun a b => (hs a b).1) (fun a b => (hs a b).2) ξ i j
  change ‖(coneSmearLinear ξ X) i j‖ ≤ _ at hh
  rw [hX] at hh
  simp only [Pi.sub_apply, Pi.smul_apply] at hh
  change ‖(coneSmearLinear ξ P) i j - (coneSmearLinear ξ Q) i j -
    (s : ℂ) • (coneSmearLinear ξ D) i j‖ ≤ _
  exact hh.trans_eq (by
    dsimp [M]
    rw [abs_of_nonneg (by unfold fourierDecay; positivity : 0 ≤ 1120 * fourierDecay ξ)]
    ring)

#print axioms physicalSmearing_hasDerivAt_zero_of_test_L1

end Graviton.SchwartzFourier
