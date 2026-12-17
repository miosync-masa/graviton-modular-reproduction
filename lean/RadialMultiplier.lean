import OneParticleFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Real radial Fourier powers preserve the actual annular core.
The weighted double multiplier identity is proved on this common domain. -/

noncomputable section

open scoped SchwartzMap ContDiff Topology RealInnerProductSpace
open Graviton.Axis Complex Filter Set

namespace Graviton.SchwartzFourier

private def multiplierFun (m : Space → ℂ) (f : V) (ξ : Space) : ℂ :=
  m ξ * ft f.val ξ

private theorem multiplier_fun_smooth (m : Space → ℂ)
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) (f : V) :
    ContDiff ℝ ∞ (multiplierFun m f) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    obtain ⟨K, hk, hz, hf⟩ := f.property
    have he : multiplierFun m f =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hz] with x hx
      simp only [multiplierFun, hf x hx, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (hm ξ hξ).mul ((ft f.val).smooth ⊤).contDiffAt

private theorem multiplier_fun_compact (m : Space → ℂ) (f : V) :
    HasCompactSupport (multiplierFun m f) := by
  obtain ⟨K, hk, _, hf⟩ := f.property
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro ξ hξ
  by_contra hn
  exact hξ (by simp only [multiplierFun, hf ξ hn, mul_zero])

private def frequencyMultiplier (m : Space → ℂ)
    (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) (f : V) : SMap :=
  (multiplier_fun_compact m f).toSchwartzMap (multiplier_fun_smooth m hm f)

/-- Scalar Fourier multiplier for symbols smooth on the punctured space. -/
def coreMultiplier (m : Space → ℂ) (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ) (f : V) : V := by
  let g := (SchwartzMap.fourierTransformCLE ℂ).symm (frequencyMultiplier m hm f)
  have he : ft g = frequencyMultiplier m hm f :=
    (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _
  refine ⟨g, ?_⟩
  obtain ⟨K, hk, hz, hf⟩ := f.property
  refine ⟨K, hk, hz, fun ξ hξ => ?_⟩
  change ft g ξ = 0
  rw [he]
  change m ξ * ft f.val ξ = 0
  rw [hf ξ hξ, mul_zero]

theorem ft_coreMultiplier (m : Space → ℂ) (hm : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ m ξ)
    (f : V) (ξ : Space) : ft (coreMultiplier m hm f).val ξ = m ξ * ft f.val ξ := by
  change ft ((SchwartzMap.fourierTransformCLE ℂ).symm (frequencyMultiplier m hm f)) ξ = _
  rw [show ft ((SchwartzMap.fourierTransformCLE ℂ).symm (frequencyMultiplier m hm f)) =
      frequencyMultiplier m hm f from (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _]
  rfl

def kNorm (ξ : Space) : ℝ := (2 * Real.pi) * ‖ξ‖

theorem kNorm_pos {ξ : Space} (hξ : ξ ≠ 0) : 0 < kNorm ξ :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hξ)

def powerSymbol (a : ℝ) (ξ : Space) : ℂ := (kNorm ξ ^ a : ℝ)

private theorem powerSymbol_smooth (a : ℝ) : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ (powerSymbol a) ξ := by
  intro ξ hξ
  have hn : ContDiffAt ℝ ∞ kNorm ξ := contDiffAt_const.mul (contDiffAt_norm ℝ hξ)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
    (hn.rpow_const_of_ne (kNorm_pos hξ).ne')

def dPower (a : ℝ) (f : V) : V := coreMultiplier (powerSymbol a) (powerSymbol_smooth a) f

theorem ft_dPower (a : ℝ) (f : V) (ξ : Space) :
    ft (dPower a f).val ξ = powerSymbol a ξ * ft f.val ξ :=
  ft_coreMultiplier _ _ _ _

theorem dPower_add_exponent (a b : ℝ) (f : V) :
    dPower a (dPower b f) = dPower (a + b) f := by
  apply ftV_injective
  ext ξ
  simp only [ft_dPower]
  by_cases hξ : ξ = 0
  · subst ξ
    rw [ftV_zero_at_origin, mul_zero, mul_zero, mul_zero]
  · rw [← mul_assoc, powerSymbol, powerSymbol, powerSymbol,
      Real.rpow_add (kNorm_pos hξ), Complex.ofReal_mul]

theorem dPower_zero (f : V) : dPower 0 f = f := by
  apply ftV_injective
  ext ξ
  simp [ft_dPower, powerSymbol]

theorem dPower_two (f : V) : dPower 2 f = negativeLapV f := by
  apply ftV_injective
  ext ξ
  rw [ft_dPower, ft_negativeLapV, powerSymbol, Real.rpow_two, waveNumberSq_norm]
  push_cast
  simp [kNorm, mul_pow]

/-- Directional derivative of the complex-valued radius. -/
private def cd (i : Axis) (F : Space → ℂ) (ξ : Space) : ℂ :=
  fderiv ℝ F ξ (basis i)

def radius (ξ : Space) : ℂ := ‖ξ‖

private theorem radius_diff {ξ : Space} (hξ : ξ ≠ 0) : DifferentiableAt ℝ radius ξ :=
  Complex.ofRealCLM.differentiableAt.comp ξ ((contDiffAt_norm ℝ hξ).differentiableAt
    (by exact (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)))

private theorem radius_ne {ξ : Space} (hξ : ξ ≠ 0) : radius ξ ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)

private theorem cd_mul (i : Axis) {F G : Space → ℂ} {ξ : Space}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    cd i (fun u => F u * G u) ξ = cd i F ξ * G ξ + F ξ * cd i G ξ := by
  unfold cd
  rw [fderiv_fun_mul hF hG]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cd_add (i : Axis) {F G : Space → ℂ} {ξ : Space}
    (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ) :
    cd i (fun u => F u + G u) ξ = cd i F ξ + cd i G ξ := by
  change fderiv ℝ (F + G) ξ (basis i) = _
  rw [fderiv_add hF hG, ContinuousLinearMap.add_apply]
  rfl

private theorem cd_radius (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    cd i radius ξ = coordCLM i ξ / radius ξ := by
  have hnorm := Complex.ofRealCLM.hasFDerivAt.comp ξ
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have hh : cd i (fun u => radius u * radius u) ξ = 2 * coordCLM i ξ := by
    have hh' : HasFDerivAt (fun u => radius u * radius u)
        (Complex.ofRealCLM.comp (2 • (innerSL ℝ ξ))) ξ := by
      convert hnorm using 1
      funext u
      simp [radius, pow_two]
    unfold cd
    rw [hh'.fderiv]
    change ((2 • (innerSL ℝ ξ)) (basis i) : ℂ) = _
    simp [coordCLM_apply, basis, EuclideanSpace.inner_single_right, two_smul]
    ring
  rw [cd_mul i (radius_diff hξ) (radius_diff hξ)] at hh
  apply (eq_div_iff (radius_ne hξ)).2
  linear_combination hh / 2

private theorem cd_radius_eventual (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    cd i radius =ᶠ[𝓝 ξ] fun u => coordCLM i u / radius u := by
  have he : ∀ᶠ u : Space in 𝓝 ξ, u ∈ ({0} : Set Space)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hξ
  filter_upwards [he] with u hu
  exact cd_radius i hu

private theorem cd_radius_diff (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    DifferentiableAt ℝ (cd i radius) ξ := by
  have hi : DifferentiableAt ℝ (fun u => (radius u)⁻¹) ξ :=
    (differentiableAt_inv (𝕜 := ℝ) (radius_ne hξ)).comp ξ (radius_diff hξ)
  exact (((coordCLM i).differentiable ξ).mul hi).congr_of_eventuallyEq
    (by simpa only [div_eq_mul_inv] using (cd_radius_eventual i hξ))

private theorem cd_cd_radius (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    radius ξ * cd i (cd i radius) ξ = 1 - (coordCLM i ξ / radius ξ)^2 := by
  have hh : (fun u => radius u * cd i radius u) =ᶠ[𝓝 ξ] (coordCLM i : Space → ℂ) := by
    have hn : ∀ᶠ u : Space in 𝓝 ξ, u ∈ ({0} : Set Space)ᶜ :=
      isClosed_singleton.isOpen_compl.mem_nhds hξ
    filter_upwards [cd_radius_eventual i hξ, hn] with u hu huv
    rw [hu]
    field_simp [radius_ne huv]
  have h : cd i (fun u => radius u * cd i radius u) ξ = 1 := by
    unfold cd
    -- Retain the inner derivative as an application of cd.
    change fderiv ℝ (fun u => radius u * cd i radius u) ξ (basis i) = 1
    rw [hh.fderiv_eq, ContinuousLinearMap.fderiv, coord_basis, if_pos rfl]
  rw [cd_mul _ (radius_diff hξ) (cd_radius_diff i hξ), cd_radius i hξ] at h
  linear_combination h

private theorem cd_partial (i : Axis) (F : SMap) (ξ : Space) :
    cd i F ξ = partialD i F ξ := rfl

private theorem radius_times_partial2 (i : Axis) (F G : SMap)
    (hG : ∀ u, G u = radius u * F u) {ξ : Space} (hξ : ξ ≠ 0) :
    radius ξ * partialD i (partialD i G) ξ =
      radius ξ ^ 2 * partialD i (partialD i F) ξ + 2 * coordCLM i ξ * partialD i F ξ +
      (1 - (coordCLM i ξ / radius ξ)^2) * F ξ := by
  have he : (fun u => partialD i G u) =ᶠ[𝓝 ξ] fun u =>
      cd i radius u * F u + radius u * partialD i F u := by
    have hh : ∀ᶠ u : Space in 𝓝 ξ, u ∈ ({0} : Set Space)ᶜ :=
      isClosed_singleton.isOpen_compl.mem_nhds hξ
    filter_upwards [hh] with u hu
    rw [← cd_partial, show (G : Space → ℂ) = _ from funext hG,
      cd_mul _ (radius_diff hu) (F.differentiable u), cd_partial]
  have hp : partialD i (partialD i G) ξ =
      cd i (fun u => cd i radius u * F u + radius u * partialD i F u) ξ :=
    congrArg (fun d : Space →L[ℝ] ℂ => d (basis i)) he.fderiv_eq
  have hA : DifferentiableAt ℝ (fun u => cd i radius u * F u) ξ :=
    (cd_radius_diff i hξ).mul (F.differentiable ξ)
  have hB : DifferentiableAt ℝ (fun u => radius u * partialD i F u) ξ :=
    (radius_diff hξ).mul ((partialD i F).differentiable ξ)
  rw [hp, cd_add _ hA hB,
    cd_mul _ (cd_radius_diff i hξ) (F.differentiable ξ),
    cd_mul _ (radius_diff hξ) ((partialD i F).differentiable ξ),
    cd_partial, cd_partial, cd_radius i hξ]
  have hh := cd_cd_radius i hξ
  linear_combination (norm := skip) hh * F ξ
  field_simp [radius_ne hξ]
  ring

/-- The 3-dimensional radial product rule |ξ| Δξ(|ξ|F). -/
theorem radial_laplace_product (F G : SMap) (hG : ∀ u, G u = radius u * F u)
    {ξ : Space} (hξ : ξ ≠ 0) :
    radius ξ * frequencyLap G ξ =
      radius ξ ^ 2 * frequencyLap F ξ + 2 * frequencyEuler F ξ + 2 * F ξ := by
  simp only [frequencyLap, frequencyEuler, SchwartzMap.add_apply, coordMul_apply]
  have hs := coordSq_sum ξ
  change _ = radius ξ ^ 2 at hs
  have ha (i : Axis) := radius_times_partial2 i F G hG hξ
  field_simp [radius_ne hξ] at ha
  linear_combination (norm := skip) (ha x + ha y + ha z - hs * F ξ) / radius ξ ^ 2
  field_simp [radius_ne hξ]
  ring

/-- D N D = L_N + 1/R, on the very same scalar core as the §5 calculation. -/
theorem dPower_lapse_dPower (R : ℝ) (hR : R ≠ 0) (f : V) :
    dPower 1 (nV R (dPower 1 f)) = metricLin R hR f + cV R f := by
  apply ftV_injective
  ext ξ
  by_cases hξ : ξ = 0
  · subst ξ
    rw [ftV_zero_at_origin, ftV_zero_at_origin]
  let F := ft f.val
  let G := scaleK⁻¹ • ft (dPower 1 f).val
  have hG (u : Space) : G u = radius u * F u := by
    simp only [G, F, SchwartzMap.smul_apply, smul_eq_mul, ft_dPower, powerSymbol,
      Real.rpow_one]
    change scaleK⁻¹ * ((kNorm u : ℂ) * F u) = radius u * F u
    have hku : (kNorm u : ℂ) = scaleK * radius u := by
      simp [kNorm, scaleK, radius]
    rw [hku, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ scaleK_ne_zero, one_mul]
  have hF : ft (dPower 1 f).val = scaleK • G := by
    simp only [G, smul_smul, mul_inv_cancel₀ scaleK_ne_zero, one_smul]
  have hl := radial_laplace_product F G hG hξ
  have hN : (nV R (dPower 1 f)).val = lapseMul R (dPower 1 f).val := rfl
  rw [ft_dPower, hN, ft_lapse, hF]
  have hc : ft (cV R f).val ξ = (1 / (R : ℂ)) * F ξ := by
    change ft ((1 / (R : ℂ)) • f.val) ξ = _
    rw [map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  rw [show ft (metricLin R hR f + cV R f).val ξ =
    ft (metricLin R hR f).val ξ + ft (cV R f).val ξ by
      change ft ((metricLin R hR f).val + (cV R f).val) ξ = _
      simp only [map_add, SchwartzMap.add_apply], hc, ft_metricLin]
  have hLs : frequencyLap (scaleK • G) = scaleK • frequencyLap G := by
    simp only [frequencyLap, map_smul, smul_add]
  rw [hLs]
  simp only [SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul, powerSymbol, Real.rpow_one]
  have hku : (kNorm ξ : ℂ) = scaleK * radius ξ := by simp [kNorm, scaleK, radius]
  change _ * (((R : ℂ) / 2) * (scaleK * G ξ) +
    (1 / (2 * (R : ℂ))) / scaleK^2 * (scaleK * frequencyLap G ξ)) =
    1 / (2 * (R : ℂ)) * ((R : ℂ)^2 * (scaleK * radius ξ)^2 * F ξ +
      radius ξ^2 * frequencyLap F ξ + 2 * frequencyEuler F ξ) + (1 / (R : ℂ)) * F ξ
  rw [hku, hG]
  linear_combination (norm := skip) (1 / (2 * (R : ℂ))) * hl
  field_simp [scaleK_ne_zero, Complex.ofReal_ne_zero.mpr hR]
  ring

#print axioms dPower_add_exponent
#print axioms radial_laplace_product
#print axioms dPower_lapse_dPower

end Graviton.SchwartzFourier
