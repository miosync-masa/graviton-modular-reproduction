import OneParticleCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The cutoff commutator on the actual Cartesian Fourier core.
No angular eigenbasis or radial endpoint theorem is used. -/

noncomputable section

open scoped SchwartzMap ContDiff RealInnerProductSpace Topology ENNReal
open Filter Set Metric MeasureTheory
open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

/-- Cartesian directional derivative, also for functions outside Schwartz space. -/
def cutD (i : Axis) (f : Space → ℂ) (ξ : Space) : ℂ :=
  fderiv ℝ f ξ (basis i)

private theorem cutD_mul (i : Axis) {f g : Space → ℂ} {ξ : Space}
    (hf : DifferentiableAt ℝ f ξ) (hg : DifferentiableAt ℝ g ξ) :
    cutD i (fun z => f z * g z) ξ = cutD i f ξ * g ξ + f ξ * cutD i g ξ := by
  unfold cutD
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem cutD_diff (i : Axis) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (cutD i f) := by
  exact ((hf.fderiv_right (m := 1) (by norm_num; exact WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const).differentiable (by simp)

private theorem cutD₂_mul (i : Axis) {f g : Space → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (ξ : Space) :
    cutD i (cutD i (fun z => f z * g z)) ξ =
      cutD i (cutD i f) ξ * g ξ + 2 * cutD i f ξ * cutD i g ξ +
        f ξ * cutD i (cutD i g) ξ := by
  have h₁ : cutD i (fun z => f z * g z) =
      (fun z => cutD i f z * g z + f z * cutD i g z) :=
    funext fun z => cutD_mul i (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)
  rw [h₁]
  have hdf := cutD_diff i hf ξ
  have hdg := cutD_diff i hg ξ
  have hf' := hf.differentiable (by simp) ξ
  have hg' := hg.differentiable (by simp) ξ
  rw [show cutD i (fun z => cutD i f z * g z + f z * cutD i g z) ξ =
      cutD i (fun z => cutD i f z * g z) ξ + cutD i (fun z => f z * cutD i g z) ξ by
    unfold cutD
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (basis i))
      (fderiv_fun_add (hdf.mul hg') (hf'.mul hdg))]
  rw [cutD_mul i hdf hg', cutD_mul i hf' hdg]
  ring

/-- The explicit Cartesian cutoff error before the TT projection and powers. -/
def metricCutError (R : ℝ) (m F : Space → ℂ) (ξ : Space) : ℂ :=
  (1 / (2 * (R : ℂ))) *
    ((‖ξ‖ : ℂ)^2 *
      ((cutD x (cutD x m) ξ + cutD y (cutD y m) ξ + cutD z (cutD z m) ξ) * F ξ +
        2 * (cutD x m ξ * cutD x F ξ + cutD y m ξ * cutD y F ξ +
          cutD z m ξ * cutD z F ξ)) +
      2 * (coordCLM x ξ * cutD x m ξ + coordCLM y ξ * cutD y m ξ +
        coordCLM z ξ * cutD z m ξ) * F ξ)

/-- The zeroth-order multiplier cancels. The remaining terms are the
second-order product rule and the contribution of the Euler derivative. -/
theorem metricLin_cutoff (R : ℝ) (hR : R ≠ 0) (m : Space → ℂ)
    (hm : ContDiff ℝ ∞ m) (f : V) (ξ : Space) :
    ft (metricLin R hR (coreMultiplier m (fun z _ => hm.contDiffAt (x := z)) f)).val ξ -
        m ξ * ft (metricLin R hR f).val ξ =
      metricCutError R m (ft f.val) ξ := by
  let g := coreMultiplier m (fun z _ => hm.contDiffAt (x := z)) f
  let F : Space → ℂ := ft f.val
  have he : (fun ξ => ft g.val ξ) = fun ξ => m ξ * F ξ :=
    funext (ft_coreMultiplier m _ f)
  have hF : ContDiff ℝ ∞ F := (ft f.val).smooth ⊤
  have h₁ (i : Axis) :
      partialD i (ft g.val) ξ = cutD i m ξ * F ξ + m ξ * cutD i F ξ := by
    change cutD i (fun ξ => ft g.val ξ) ξ = _
    rw [he, cutD_mul i (hm.differentiable (by simp) ξ) (hF.differentiable (by simp) ξ)]
  have h₂ (i : Axis) :
      partialD i (partialD i (ft g.val)) ξ =
        cutD i (cutD i m) ξ * F ξ + 2 * cutD i m ξ * cutD i F ξ +
          m ξ * cutD i (cutD i F) ξ := by
    change cutD i (cutD i (fun ξ => ft g.val ξ)) ξ = _
    rw [he, cutD₂_mul i hm hF ξ]
  change ft (metricLin R hR g).val ξ - m ξ * ft (metricLin R hR f).val ξ = _
  rw [ft_metricLin R hR g ξ, ft_metricLin R hR f ξ, congrFun he ξ]
  simp only [frequencyLap, frequencyEuler, SchwartzMap.add_apply, coordMul_apply, h₁, h₂]
  unfold metricCutError
  change _ = (1 / (2 * (R : ℂ))) *
    ((‖ξ‖ : ℂ)^2 * ((cutD x (cutD x m) ξ + cutD y (cutD y m) ξ +
      cutD z (cutD z m) ξ) * F ξ + 2 * (cutD x m ξ * cutD x F ξ +
      cutD y m ξ * cutD y F ξ + cutD z m ξ * cutD z F ξ)) +
      2 * (coordCLM x ξ * cutD x m ξ + coordCLM y ξ * cutD y m ξ +
        coordCLM z ξ * cutD z m ξ) * F ξ)
  simp only [show ∀ i, partialD i (ft f.val) ξ = cutD i F ξ from fun _ => rfl,
    show ∀ i, partialD i (partialD i (ft f.val)) ξ = cutD i (cutD i F) ξ from fun _ => rfl]
  ring

/-- Apply a scalar Fourier cutoff componentwise. -/
def cutTensor (m : Space → ℂ) (hm : ContDiff ℝ ∞ m) (T : CoreTensor) : CoreTensor :=
  fun i j => coreMultiplier m (fun u _ => hm.contDiffAt (x := u)) (T i j)

private theorem project_scale_cut (n : Vec ℂ) (T : Tensor ℂ) (c : ℂ) (i j : Axis) :
    project n (fun a b => c * T a b) i j = c * project n T i j := by
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

private theorem project_sub_cut (n : Vec ℂ) (S T : Tensor ℂ) (i j : Axis) :
    project n (fun a b => S a b - T a b) i j = project n S i j - project n T i j := by
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

private theorem cut_project_comm (m : Space → ℂ) (hm : ContDiff ℝ ∞ m) (T : CoreTensor) :
    ballProjector (cutTensor m hm T) = cutTensor m hm (ballProjector T) := by
  funext i j
  apply ftV_injective
  ext ξ
  change ft (ballProjector (cutTensor m hm T) i j).val ξ =
    ft (coreMultiplier m _ (ballProjector T i j)).val ξ
  rw [modeProject_core, ft_coreMultiplier, modeProject_core]
  simp only [cutTensor, ft_coreMultiplier, project_scale_cut]

private theorem cut_power_comm (m : Space → ℂ) (hm : ContDiff ℝ ∞ m)
    (a : ℝ) (T : CoreTensor) :
    tensorPower a (cutTensor m hm T) = cutTensor m hm (tensorPower a T) := by
  funext i j
  apply ftV_injective
  ext ξ
  simp only [tensorPower, cutTensor, ft_coreMultiplier, ft_dPower]
  ring

/-- Exact commutator for the actual projected one-particle operator. -/
theorem kCore_cutoff (R : ℝ) (hR : R ≠ 0) (m : Space → ℂ)
    (hm : ContDiff ℝ ∞ m) (T : CoreTensor) (ξ : Space) (i j : Axis) :
    ft (kCore R hR (cutTensor m hm T) i j).val ξ -
      m ξ * ft (kCore R hR T i j).val ξ =
    powerSymbol (-1 / 2) ξ * project (unitDirection ξ) (fun a b =>
      metricCutError R m (ft (ballProjector (tensorPower (-1 / 2) T) a b).val) ξ) i j := by
  unfold kCore
  rw [cut_power_comm, cut_project_comm]
  simp only [tensorPower, ft_dPower, modeProject_core, weightedTensor]
  rw [← mul_left_comm (powerSymbol (-1 / 2) ξ) (m ξ), ← mul_sub,
    ← project_scale_cut, ← project_sub_cut]
  congr 1
  apply congrFun (congrFun (congrArg (project (unitDirection ξ)) (funext fun a => funext fun b => ?_)) i) j
  exact metricLin_cutoff R hR m hm _ ξ

/-- An arbitrary punctured-smooth Fourier component enters the existing
Schwartz core once it vanishes off a compact set avoiding zero. -/
def ofAnnularFourier (F : Space → ℂ) (hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ)
    (K : Set Space) (hK : IsCompact K) (h0 : (0 : Space) ∉ K)
    (hF0 : ∀ ξ ∉ K, F ξ = 0) : V := by
  have hc : HasCompactSupport F := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun ξ hξ => by by_contra hn; exact hξ (hF0 ξ hn)) hK.isClosed)
  have hs : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ = 0
    · subst ξ
      apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h0] with u hu
      exact hF0 u hu
    · exact hF ξ hξ
  let G := hc.toSchwartzMap hs
  let f := (SchwartzMap.fourierTransformCLE ℂ).symm G
  refine ⟨f, K, hK, h0, fun ξ hξ => ?_⟩
  change ft f ξ = 0
  rw [show ft f = G from (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply G]
  exact hF0 ξ hξ

theorem ft_ofAnnularFourier (F : Space → ℂ) (hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ)
    (K : Set Space) (hK : IsCompact K) (h0 : (0 : Space) ∉ K)
    (hF0 : ∀ ξ ∉ K, F ξ = 0) (ξ : Space) :
    ft (ofAnnularFourier F hF K hK h0 hF0).val ξ = F ξ := by
  unfold ofAnnularFourier
  change ((SchwartzMap.fourierTransformCLE ℂ) ((SchwartzMap.fourierTransformCLE ℂ).symm _)) ξ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Fixed smooth bump used at both scales. -/
def cutoffBump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Inner scale 1/(n+1) and outer scale n+1; both transitions are smooth. -/
def annularCutoff (n : ℕ) (ξ : Space) : ℂ :=
  ((cutoffBump (((n : ℝ) + 1)⁻¹ • ξ) *
      (1 - cutoffBump (((n : ℝ) + 1) • ξ))) : ℝ)

theorem annularCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (annularCutoff n) := by
  apply Complex.ofRealCLM.contDiff.comp
  exact (cutoffBump.contDiff.comp (contDiff_const.smul contDiff_id)).mul
    (contDiff_const.sub (cutoffBump.contDiff.comp (contDiff_const.smul contDiff_id)))

def cutoffAnnulus (n : ℕ) : Set Space :=
  closedBall 0 (2 * ((n : ℝ) + 1)) ∩ {ξ | ((n : ℝ) + 1)⁻¹ ≤ ‖ξ‖}

theorem cutoffAnnulus_compact (n : ℕ) : IsCompact (cutoffAnnulus n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem zero_not_cutoffAnnulus (n : ℕ) : (0 : Space) ∉ cutoffAnnulus n := by
  intro h
  have hp : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hg := h.2
  simp only [mem_setOf_eq, norm_zero] at hg
  exact hp.not_ge hg

private theorem bump_one {ξ : Space} (h : ‖ξ‖ ≤ 1) : cutoffBump ξ = 1 :=
  cutoffBump.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right, cutoffBump] using h)

private theorem bump_zero {ξ : Space} (h : 2 ≤ ‖ξ‖) : cutoffBump ξ = 0 :=
  cutoffBump.zero_of_le_dist (by simpa [dist_zero_right, cutoffBump] using h)

theorem annularCutoff_zero (n : ℕ) {ξ : Space} (h : ξ ∉ cutoffAnnulus n) :
    annularCutoff n ξ = 0 := by
  let r := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  by_cases hc : ‖ξ‖ ≤ 2 * r
  · have hi : ‖ξ‖ < r⁻¹ := by
      by_contra! he
      exact h ⟨by simpa [mem_closedBall, dist_zero_right, r] using hc, he⟩
    have hb : ‖r • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (le_div_iff₀' hr).mp (by simpa [one_div] using hi.le)
    change ((cutoffBump (r⁻¹ • ξ) * (1 - cutoffBump (r • ξ)) : ℝ) : ℂ) = 0
    rw [bump_one hb]
    simp
  · have hb : 2 ≤ ‖r⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
      exact (le_div_iff₀ hr).mpr (le_of_not_ge hc)
    change ((cutoffBump (r⁻¹ • ξ) * (1 - cutoffBump (r • ξ)) : ℝ) : ℂ) = 0
    rw [bump_zero hb]
    simp

/-- At every nonzero frequency the cutoff is eventually identically
one on a neighborhood, not just at the given point. -/
theorem annularCutoff_eventually_one {ξ : Space} (hξ : ξ ≠ 0) :
    ∀ᶠ n in atTop, annularCutoff n =ᶠ[𝓝 ξ] (fun _ => 1) := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖ξ‖ (2 / ‖ξ‖))
  filter_upwards [eventually_ge_atTop N] with n hn
  let r := (n : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hNr : (N : ℝ) ≤ r := by
    dsimp [r]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h₁ : ‖ξ‖ < r := ((le_max_left _ _).trans_lt hN).trans_le hNr
  have h₂ : 2 < r * ‖ξ‖ :=
    (div_lt_iff₀ hpos).mp (((le_max_right _ _).trans_lt hN).trans_le hNr)
  have ho₁ : IsOpen {u : Space | ‖u‖ < r} := isOpen_lt continuous_norm continuous_const
  have ho₂ : IsOpen {u : Space | 2 < r * ‖u‖} := isOpen_lt continuous_const
    (continuous_const.mul continuous_norm)
  filter_upwards [ho₁.mem_nhds h₁, ho₂.mem_nhds h₂] with u hu₁ hu₂
  have hb₁ : ‖r⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr).mpr (by simpa using hu₁.le)
  have hb₂ : 2 ≤ ‖r • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hu₂.le
  change ((cutoffBump (r⁻¹ • u) * (1 - cutoffBump (r • u)) : ℝ) : ℂ) = 1
  rw [bump_one hb₁, bump_zero hb₂]
  simp

private theorem cutD_congr {m q : Space → ℂ} {ξ : Space} (h : m =ᶠ[𝓝 ξ] q) (i : Axis) :
    cutD i m ξ = cutD i q ξ := by
  unfold cutD
  rw [h.fderiv_eq]

private theorem cutD_congr_nhds {m q : Space → ℂ} {ξ : Space} (h : m =ᶠ[𝓝 ξ] q) (i : Axis) :
    cutD i m =ᶠ[𝓝 ξ] cutD i q := by
  filter_upwards [eventually_eventually_nhds.mpr h] with u hu
  exact cutD_congr hu i

/-- The commutator vanishes eventually at each nonzero frequency, including
all first- and second-order cutoff derivative terms. -/
theorem metricCutError_eventually_zero (R : ℝ) (F : Space → ℂ)
    {ξ : Space} (hξ : ξ ≠ 0) :
    ∀ᶠ n in atTop, metricCutError R (annularCutoff n) F ξ = 0 := by
  filter_upwards [annularCutoff_eventually_one hξ] with n hn
  have h₁ (i : Axis) : cutD i (annularCutoff n) ξ = 0 := by
    rw [cutD_congr hn i]
    simp [cutD]
  have h₂ (i : Axis) : cutD i (cutD i (annularCutoff n)) ξ = 0 := by
    rw [cutD_congr (cutD_congr_nhds hn i) i]
    rw [show cutD i (fun _ => (1 : ℂ)) = (fun _ => 0) from funext fun u => by simp [cutD]]
    simp [cutD]
  simp [metricCutError, h₁, h₂]

/-- An arbitrary punctured-smooth profile has cutoffs in the existing space V. -/
def truncateFourier (F : Space → ℂ) (hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ) (n : ℕ) : V :=
  ofAnnularFourier (fun ξ => annularCutoff n ξ * F ξ)
    (fun ξ hξ => (annularCutoff_smooth n).contDiffAt.mul (hF ξ hξ))
    (cutoffAnnulus n) (cutoffAnnulus_compact n) (zero_not_cutoffAnnulus n)
    (fun ξ hξ => by simp only [annularCutoff_zero n hξ, zero_mul])

theorem ft_truncateFourier (F : Space → ℂ) (hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ)
    (n : ℕ) (ξ : Space) :
    ft (truncateFourier F hF n).val ξ = annularCutoff n ξ * F ξ :=
  ft_ofAnnularFourier _ _ _ _ _ _ ξ

/-- The annular approximation preserves TT directly, without spectral sectors. -/
theorem truncateFourier_TT (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    (hSym : ∀ ξ i j, F ξ i j = F ξ j i)
    (hTT : ∀ ξ i j, project (unitDirection ξ) (F ξ) i j = F ξ i j)
    (n : ℕ) :
    TT (pack (fun i j => truncateFourier (fun ξ => F ξ i j) (hF i j) n)).val := by
  let T : CoreTensor := fun i j => truncateFourier (fun ξ => F ξ i j) (hF i j) n
  have hs (i j : Axis) : T i j = T j i := by
    apply ftV_injective
    ext ξ
    change ft (truncateFourier _ _ n).val ξ = ft (truncateFourier _ _ n).val ξ
    rw [ft_truncateFourier, ft_truncateFourier, hSym]
  have hp : ballProjector T = T := by
    funext i j
    apply ftV_injective
    ext ξ
    change ft (ballProjector T i j).val ξ = ft (truncateFourier _ _ n).val ξ
    rw [modeProject_core, ft_truncateFourier]
    have hh (a b : Axis) : ft (T a b).val ξ = annularCutoff n ξ * F ξ a b :=
      ft_truncateFourier _ _ n ξ
    simp only [hh, project_scale_cut, hTT]
  change TT (pack T).val
  rw [← hp]
  unfold ballProjector
  rw [pack_unpack]
  exact projectPosition_range_TT _ (fun i j => congrArg Subtype.val (hs i j))

/-- Cartesian differential expression before projection and radial conjugation. -/
def metricExpr (R : ℝ) (F : Space → ℂ) (ξ : Space) : ℂ :=
  (1 / (2 * (R : ℂ))) *
    ((R : ℂ)^2 * (scaleK * (‖ξ‖ : ℂ))^2 * F ξ +
      (‖ξ‖ : ℂ)^2 * (cutD x (cutD x F) ξ + cutD y (cutD y F) ξ + cutD z (cutD z F) ξ) +
      2 * (cutD x F ξ * coordCLM x ξ + cutD y F ξ * coordCLM y ξ + cutD z F ξ * coordCLM z ξ))

/-- The physical Fourier differential expression. This is not an assertion
that a given profile lies in an unbounded operator domain. -/
def kFourierExpr (R : ℝ) (F : Space → Tensor ℂ) (ξ : Space) : Tensor ℂ :=
  fun i j => powerSymbol (-1 / 2) ξ * project (unitDirection ξ) (fun a b =>
    metricExpr R (fun u => project (unitDirection u)
      (fun c d => powerSymbol (-1 / 2) u * F u c d) a b) ξ) i j

theorem ft_kCore_expr (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) (ξ : Space) (i j : Axis) :
    ft (kCore R hR T i j).val ξ =
      kFourierExpr R (fun u a b => ft (T a b).val u) ξ i j := by
  let S := ballProjector (tensorPower (-1 / 2) T)
  have hs (a b : Axis) : (fun u => ft (S a b).val u) = fun u =>
      project (unitDirection u) (fun c d => powerSymbol (-1 / 2) u * ft (T c d).val u) a b := by
    funext u
    simp only [S, modeProject_core, tensorPower, ft_dPower]
  unfold kCore kFourierExpr
  rw [show ballProjector (tensorPower (-1 / 2) T) = S from rfl]
  simp only [tensorPower, ft_dPower, modeProject_core, weightedTensor]
  congr 1
  apply congrFun (congrFun (congrArg (project (unitDirection ξ)) (funext fun a => funext fun b => ?_)) i) j
  rw [← hs a b, ft_metricLin R hR]
  rfl

private theorem metricExpr_congr {F G : Space → ℂ} {ξ : Space}
    (R : ℝ) (h : F =ᶠ[𝓝 ξ] G) : metricExpr R F ξ = metricExpr R G ξ := by
  unfold metricExpr
  rw [h.eq_of_nhds]
  simp only [cutD_congr h, cutD_congr (cutD_congr_nhds h _)]

theorem kFourierExpr_congr {F G : Space → Tensor ℂ} {ξ : Space} (R : ℝ)
    (h : F =ᶠ[𝓝 ξ] G) : kFourierExpr R F ξ = kFourierExpr R G ξ := by
  funext i j
  unfold kFourierExpr
  congr 1
  apply congrFun (congrFun (congrArg (project (unitDirection ξ)) (funext fun a => funext fun b => ?_)) i) j
  apply metricExpr_congr
  filter_upwards [h] with u hu
  rw [hu]

/-- The images of physical annular approximants stabilize pointwise off the
origin to the uncut differential expression. No identification of that
expression with the conformal generator, or L² bound, is used. -/
theorem kCore_truncate_eventually_eq (R : ℝ) (hR : R ≠ 0) (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    {ξ : Space} (hξ : ξ ≠ 0) (i j : Axis) :
    ∀ᶠ n in atTop, ft (kCore R hR
      (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val ξ =
        kFourierExpr R F ξ i j := by
  filter_upwards [annularCutoff_eventually_one hξ] with n hn
  rw [ft_kCore_expr]
  have he : (fun u a b => ft (truncateFourier (fun z => F z a b) (hF a b) n).val u)
      =ᶠ[𝓝 ξ] F := by
    filter_upwards [hn] with u hu
    funext a b
    rw [ft_truncateFourier, hu, one_mul]
  rw [kFourierExpr_congr R he]

private theorem cutoff_norm_sub_one_le (n : ℕ) (ξ : Space) :
    ‖annularCutoff n ξ - 1‖ ≤ 1 := by
  let a := cutoffBump (((n : ℝ) + 1)⁻¹ • ξ)
  let b := cutoffBump (((n : ℝ) + 1) • ξ)
  have ha : 0 ≤ a := cutoffBump.nonneg
  have hb : 0 ≤ 1 - b := sub_nonneg.mpr cutoffBump.le_one
  have hab : a * (1 - b) ≤ 1 := mul_le_one₀ cutoffBump.le_one hb (by
    have : 0 ≤ b := cutoffBump.nonneg
    linarith)
  change ‖((a * (1 - b) : ℝ) : ℂ) - 1‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hab)]
  linarith [mul_nonneg ha hb]

/-- A componentwise L² dominated convergence lemma for sequences that
eventually agree with their pointwise limit almost everywhere. -/
private theorem intoL2_tendsto_of_eventual (G : ℕ → SMap) (F B : Space → ℂ)
    (hF : MemLp F 2 volume) (hB : MemLp B 2 volume)
    (he : ∀ᵐ ξ ∂volume, ∀ᶠ n in atTop, G n ξ = F ξ)
    (hb : ∀ n, ∀ᵐ ξ ∂volume, ‖G n ξ - F ξ‖ ≤ ‖B ξ‖) :
    Tendsto (fun n => intoL2 (G n)) atTop (𝓝 (hF.toLp F)) := by
  have h₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : Tendsto (fun n => ∫⁻ ξ, ‖G n ξ - F ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure Space))
      (F := fun n ξ => ‖G n ξ - F ξ‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (f := fun _ => 0) (fun ξ => ‖B ξ‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun n => (((G n).continuous.aestronglyMeasurable.sub hF.1).aemeasurable.enorm).pow_const _)
      (fun n => (hb n).mono fun ξ hξ => ENNReal.rpow_le_rpow (by
        exact ENNReal.coe_le_coe.mpr (show ‖G n ξ - F ξ‖₊ ≤ ‖B ξ‖₊ from hξ)) ENNReal.toReal_nonneg)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h₀ hTop hB.2).ne
      (he.mono fun ξ hξ => tendsto_nhds_of_eventually_eq (hξ.mono fun n hn => by simp [hn]))
    simpa using h
  apply Lp.tendsto_Lp_of_tendsto_eLpNorm F hF
  have hf (n : ℕ) :
      eLpNorm (⇑(intoL2 (G n)) - F) 2 volume =
        (∫⁻ ξ, ‖G n ξ - F ξ‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    have ha : ⇑(intoL2 (G n)) =ᵐ[volume] (G n : Space → ℂ) := (G n).coeFn_toLp 2 volume
    rw [eLpNorm_congr_ae (ha.sub (EventuallyEq.rfl : F =ᵐ[volume] F)),
      eLpNorm_eq_lintegral_rpow_enorm h₀ hTop]
    rfl
  simp_rw [hf]
  have hc := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt
    (x := (0 : ℝ≥0∞))
  simpa [Function.comp_def] using hc.tendsto.comp hd

/-- The cutoff approximants converge in the one-particle Fourier L² norm. -/
theorem truncateFourier_tendsto_L2 (F : Space → ℂ)
    (hF : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ F ξ) (hL : MemLp F 2 volume) :
    Tendsto (fun n => intoL2 (ft (truncateFourier F hF n).val)) atTop (𝓝 (hL.toLp F)) := by
  apply intoL2_tendsto_of_eventual _ F F hL hL
  · have hz : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
      simpa only [mem_singleton_iff] using (countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)
    filter_upwards [hz] with ξ hξ
    filter_upwards [annularCutoff_eventually_one hξ] with n hn
    rw [ft_truncateFourier, hn.eq_of_nhds, one_mul]
  · intro n
    refine Eventually.of_forall fun ξ => ?_
    rw [ft_truncateFourier, ← sub_one_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_norm_sub_one_le n ξ)

/-- L² convergence of a cutoff image reduces to a single square-integrable
majorant for its error. The actual physical majorant is a separate estimate. -/
theorem kCore_truncate_tendsto_L2 (R : ℝ) (hR : R ≠ 0) (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ) (i j : Axis)
    (hL : MemLp (fun ξ => kFourierExpr R F ξ i j) 2 volume)
    (B : Space → ℂ) (hB : MemLp B 2 volume)
    (hb : ∀ n, ∀ᵐ ξ ∂volume, ‖ft (kCore R hR
        (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val ξ -
        kFourierExpr R F ξ i j‖ ≤ ‖B ξ‖) :
    Tendsto (fun n => intoL2 (ft (kCore R hR
      (fun a b => truncateFourier (fun u => F u a b) (hF a b) n) i j).val)) atTop
      (𝓝 (hL.toLp (fun ξ => kFourierExpr R F ξ i j))) := by
  apply intoL2_tendsto_of_eventual _ _ B hL hB _ hb
  have hz : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
    simpa only [mem_singleton_iff] using (countable_singleton (0 : Space)).ae_notMem (volume : Measure Space)
  filter_upwards [hz] with ξ hξ
  exact kCore_truncate_eventually_eq R hR F hF hξ i j

#print axioms metricLin_cutoff
#print axioms kCore_cutoff
#print axioms ft_ofAnnularFourier
#print axioms truncateFourier_TT
#print axioms metricCutError_eventually_zero
#print axioms kCore_truncate_eventually_eq
#print axioms truncateFourier_tendsto_L2
#print axioms kCore_truncate_tendsto_L2

end Graviton.SchwartzFourier
