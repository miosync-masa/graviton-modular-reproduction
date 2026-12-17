import FourierCutoffBounds

/-! Cartesian estimates for restricting spacetime Schwartz tests to the
massless cone. Use the product norm on spacetime frequency, so the cone
parameterization preserves the spatial norm exactly. -/

noncomputable section

open scoped BigOperators SchwartzMap ContDiff Topology RealInnerProductSpace ENNReal
open Set Filter Metric MeasureTheory
open Graviton.Axis Complex

namespace Graviton.SchwartzFourier

/-- Directional derivative in a Cartesian basis direction, with arbitrary target. -/
def coneD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Axis) (f : Space → E) (ξ : Space) : E :=
  fderiv ℝ f ξ (basis i)

private theorem nonzero_nhds {ξ : Space} (hξ : ξ ≠ 0) :
    ∀ᶠ u : Space in 𝓝 ξ, u ≠ 0 :=
  isClosed_singleton.isOpen_compl.mem_nhds hξ

private theorem coneD_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {ξ : Space} (hf : ContDiffAt ℝ ∞ f ξ) (i : Axis) :
    ContDiffAt ℝ ∞ (coneD i f) ξ :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem coneD_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Axis) (a : ℝ) {f : Space → E} {ξ : Space} (hf : DifferentiableAt ℝ f ξ) :
    coneD i (fun u => a • f u) ξ = a • coneD i f ξ := by
  unfold coneD
  rw [fderiv_fun_const_smul hf]
  rfl

private theorem coneD_arg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Axis) (a : ℝ) (f : Space → E) (ξ : Space) :
    coneD i (fun u => f (a • u)) ξ = a • coneD i f (a • ξ) := by
  unfold coneD
  rw [fderiv_comp_smul]
  rfl

private theorem coneD_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Axis) {f g : Space → E} {ξ : Space} (he : f =ᶠ[𝓝 ξ] g) :
    coneD i f ξ = coneD i g ξ := by
  unfold coneD
  rw [he.fderiv_eq]

/-- Positive-ray homogeneity on Cartesian frequency space. -/
def RayDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : Space → E) : Prop :=
  ∀ (a : ℝ), 0 < a → ∀ ξ, f (a • ξ) = (a^m) • f ξ

private theorem ray_coneD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {m : ℕ} (h : RayDegree m f) {a : ℝ} (ha : 0 < a)
    (i : Axis) {ξ : Space} (hf : DifferentiableAt ℝ f ξ) :
    a • coneD i f (a • ξ) = (a^m) • coneD i f ξ := by
  rw [← coneD_arg_smul, show (fun u => f (a • u)) = (fun u => (a^m) • f u) from funext (h a ha),
    coneD_const_smul i _ hf]

private theorem ray_coneD₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {m : ℕ} (h : RayDegree m f)
    (hf : ∀ u ≠ 0, ContDiffAt ℝ ∞ f u) {a : ℝ} (ha : 0 < a)
    (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    (a^2) • coneD i (coneD i f) (a • ξ) = (a^m) • coneD i (coneD i f) ξ := by
  have he : (fun u => a • coneD i f (a • u)) =ᶠ[𝓝 ξ] (fun u => (a^m) • coneD i f u) := by
    filter_upwards [nonzero_nhds hξ] with u hu
    exact ray_coneD h ha i ((hf u hu).differentiableAt (by simp))
  have hsm : a • ξ ≠ 0 := smul_ne_zero ha.ne' hξ
  have hd₀ := (coneD_smoothAt (hf ξ hξ) i).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ (fun u => coneD i f (a • u)) ξ :=
    ((coneD_smoothAt (hf (a • ξ) hsm) i).differentiableAt (by simp)).comp ξ
      ((differentiableAt_const a).smul differentiableAt_id)
  have hh := coneD_eq_of_eventuallyEq i he
  rw [coneD_const_smul i a hd₁, coneD_arg_smul, coneD_const_smul i _ hd₀, smul_smul, ← pow_two] at hh
  exact hh

private def jetOnSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (i : Axis) (ξ : Space) : ℝ :=
  ‖f ξ‖ + ‖coneD i f ξ‖ + ‖coneD i (coneD i f) ξ‖

private theorem jetOnSphere_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ∀ u ≠ 0, ContDiffAt ℝ ∞ f u) (i : Axis) :
    ContinuousOn (jetOnSphere f i) (sphere (0 : Space) 1) := by
  intro ξ hξ
  have hn : ξ ≠ 0 := by
    have hh : ‖ξ‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hξ
    exact norm_ne_zero_iff.mp (by simp [hh])
  have h₀ := hf ξ hn
  have h₁ := coneD_smoothAt h₀ i
  have h₂ := coneD_smoothAt h₁ i
  exact ((h₀.continuousAt.norm.add h₁.continuousAt.norm).add h₂.continuousAt.norm).continuousWithinAt

/-- Ray homogeneity and punctured smoothness are enough to bound the
weighted zeroth, first and diagonal second Cartesian jets by C r^m. -/
theorem rayDegree_jet_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {m : ℕ} (h : RayDegree m f)
    (hf : ∀ u ≠ 0, ContDiffAt ℝ ∞ f u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ξ, ξ ≠ 0 →
      ‖f ξ‖ ≤ C * ‖ξ‖^m ∧ ‖ξ‖ * ‖coneD i f ξ‖ ≤ C * ‖ξ‖^m ∧
        ‖ξ‖^2 * ‖coneD i (coneD i f) ξ‖ ≤ C * ‖ξ‖^m := by
  let J : Space → ℝ := fun u => jetOnSphere f x u + jetOnSphere f y u + jetOnSphere f z u
  have hJ : ContinuousOn J (sphere (0 : Space) 1) :=
    ((jetOnSphere_cont hf x).add (jetOnSphere_cont hf y)).add (jetOnSphere_cont hf z)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space) 1).bddAbove_image hJ
  let C := max M 1
  refine ⟨C, le_max_right _ _, fun i ξ hξ => ?_⟩
  let r := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.mpr hξ
  let u := r⁻¹ • ξ
  have huN : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by simp [huN])
  have hrU : r • u = ξ := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hm : J u ≤ C := (hM ⟨u, by simpa [mem_sphere, dist_zero_right] using huN, rfl⟩).trans
    (le_max_left _ _)
  have hj : jetOnSphere f i u ≤ J u := by
    have hj' (j : Axis) : 0 ≤ jetOnSphere f j u := by unfold jetOnSphere; positivity
    cases i <;> dsimp only [J] <;> linarith [hj' x, hj' y, hj' z]
  have hsum : ‖f u‖ + ‖coneD i f u‖ + ‖coneD i (coneD i f) u‖ ≤ C := hj.trans hm
  have hZ : ‖f u‖ ≤ C := by linarith [norm_nonneg (coneD i f u), norm_nonneg (coneD i (coneD i f) u)]
  have h₁ : ‖coneD i f u‖ ≤ C := by linarith [norm_nonneg (f u), norm_nonneg (coneD i (coneD i f) u)]
  have h₂ : ‖coneD i (coneD i f) u‖ ≤ C := by linarith [norm_nonneg (f u), norm_nonneg (coneD i f u)]
  have eq₀ := h r hr u
  have eq₁ := ray_coneD h hr i ((hf u hu).differentiableAt (by simp))
  have eq₂ := ray_coneD₂ h hf hr i hu
  rw [hrU] at eq₀ eq₁ eq₂
  have n₀ := congrArg norm eq₀
  have n₁ := congrArg norm eq₁
  have n₂ := congrArg norm eq₂
  simp only [norm_smul, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at n₀ n₁ n₂
  change ‖f ξ‖ ≤ C * r^m ∧ r * ‖coneD i f ξ‖ ≤ C * r^m ∧
    r^2 * ‖coneD i (coneD i f) ξ‖ ≤ C * r^m
  rw [n₀,n₁,n₂]
  exact ⟨mul_le_mul_of_nonneg_left hZ (by positivity) |>.trans_eq (mul_comm _ _),
    mul_le_mul_of_nonneg_left h₁ (by positivity) |>.trans_eq (mul_comm _ _),
    mul_le_mul_of_nonneg_left h₂ (by positivity) |>.trans_eq (mul_comm _ _)⟩

abbrev SpacetimeFrequency := ℝ × Space
abbrev SpacetimeSchwartz := 𝓢(SpacetimeFrequency, ℂ)

/-- Negative temporal Fourier argument for evolution e^{itD}. -/
def masslessCone (ξ : Space) : SpacetimeFrequency := (-‖ξ‖, ξ)

theorem masslessCone_norm (ξ : Space) : ‖masslessCone ξ‖ = ‖ξ‖ := by
  simp [masslessCone, Prod.norm_def]

theorem masslessCone_smoothAt {ξ : Space} (hξ : ξ ≠ 0) : ContDiffAt ℝ ∞ masslessCone ξ :=
  (contDiffAt_norm ℝ hξ).neg.prodMk contDiffAt_id

theorem masslessCone_ray : RayDegree 1 masslessCone := by
  intro a ha ξ
  simp [masslessCone, norm_smul, Real.norm_of_nonneg ha.le, Prod.smul_mk, smul_eq_mul]

/-- Restrict a spacetime-frequency Schwartz component to the massless cone. -/
def onCone (G : SpacetimeSchwartz) (ξ : Space) : ℂ := G (masslessCone ξ)

theorem onCone_smoothAt (G : SpacetimeSchwartz) {ξ : Space} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (onCone G) ξ :=
  (G.smooth ⊤).contDiffAt.comp ξ (masslessCone_smoothAt hξ)

private theorem coneD_onCone (G : SpacetimeSchwartz) (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    coneD i (onCone G) ξ = SchwartzMap.fderivCLM ℂ G (masslessCone ξ) (coneD i masslessCone ξ) := by
  have hdq := (masslessCone_smoothAt hξ).differentiableAt (by simp)
  exact congrArg (fun L : Space →L[ℝ] ℂ => L (basis i)) ((G.hasFDerivAt _).comp ξ hdq.hasFDerivAt).fderiv

private theorem coneD₂_onCone (G : SpacetimeSchwartz) (i : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    coneD i (coneD i (onCone G)) ξ =
      SchwartzMap.fderivCLM ℂ G (masslessCone ξ) (coneD i (coneD i masslessCone) ξ) +
      SchwartzMap.fderivCLM ℂ (SchwartzMap.fderivCLM ℂ G) (masslessCone ξ)
        (coneD i masslessCone ξ) (coneD i masslessCone ξ) := by
  let L := SchwartzMap.fderivCLM ℂ G
  have he : coneD i (onCone G) =ᶠ[𝓝 ξ] (fun u => L (masslessCone u) (coneD i masslessCone u)) := by
    filter_upwards [nonzero_nhds hξ] with u hu
    exact coneD_onCone G i hu
  rw [coneD_eq_of_eventuallyEq i he]
  have hdq := (masslessCone_smoothAt hξ).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ (fun u => L (masslessCone u)) ξ := L.differentiableAt.comp ξ hdq
  have hd₂ := (coneD_smoothAt (masslessCone_smoothAt hξ) i).differentiableAt (by simp)
  change (fderiv ℝ (fun u => L (masslessCone u) (coneD i masslessCone u)) ξ) (basis i) = _
  have hL : fderiv ℝ (fun u => L (masslessCone u)) ξ =
      (fderiv ℝ L (masslessCone ξ)).comp (fderiv ℝ masslessCone ξ) :=
    ((L.hasFDerivAt _).comp ξ hdq.hasFDerivAt).fderiv
  rw [fderiv_clm_apply hd₁ hd₂, hL]
  rfl

private theorem schwartz_norm_decay {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (G : 𝓢(E,V)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖ξ‖^k * ‖G ξ‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using G.decay k 0

/-- The restriction can be nonsmooth at the apex. The correct statement is
rapid decrease of its *weighted* jets on the punctured cone, not that the
restriction itself is a Schwartz function of spatial frequency. -/
theorem onCone_weighted_decay (G : SpacetimeSchwartz) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ξ, ξ ≠ 0 →
      ‖ξ‖^k * ‖onCone G ξ‖ ≤ C ∧
      ‖ξ‖^(k+1) * ‖coneD i (onCone G) ξ‖ ≤ C ∧
      ‖ξ‖^(k+2) * ‖coneD i (coneD i (onCone G)) ξ‖ ≤ C := by
  obtain ⟨D, hD, hq⟩ := rayDegree_jet_bounds masslessCone_ray (fun _ => masslessCone_smoothAt)
  obtain ⟨A₀, ha₀, h₀⟩ := schwartz_norm_decay G k
  obtain ⟨A₁, ha₁, h₁⟩ := schwartz_norm_decay (SchwartzMap.fderivCLM ℂ G) (k+1)
  obtain ⟨A₂, ha₂, h₂⟩ := schwartz_norm_decay
    (SchwartzMap.fderivCLM ℂ (SchwartzMap.fderivCLM ℂ G)) (k+2)
  refine ⟨A₀ + 3*D*A₁ + D^2*A₂, by positivity, fun i ξ hξ => ?_⟩
  let r := ‖ξ‖
  have hr : 0 < r := norm_pos_iff.mpr hξ
  let q := masslessCone ξ
  have hqr : ‖q‖ = r := masslessCone_norm ξ
  let v := coneD i masslessCone ξ
  let w := coneD i (coneD i masslessCone) ξ
  obtain ⟨_, hv, hw⟩ := hq i ξ hξ
  have hv' : ‖v‖ ≤ D := by
    have hh : r * ‖v‖ ≤ r * D := by simpa [r, v, mul_comm] using hv
    exact (mul_le_mul_iff_of_pos_left hr).mp hh
  have hw' : r * ‖w‖ ≤ D := by
    have hh : r * (r * ‖w‖) ≤ r * D := by
      calc
        _ = r^2 * ‖w‖ := by ring
        _ ≤ _ := by simpa [r, w, mul_comm] using hw
    exact (mul_le_mul_iff_of_pos_left hr).mp hh
  have hA₀ : r^k * ‖G q‖ ≤ A₀ := by simpa only [hqr] using h₀ q
  have hA₁ : r^(k+1) * ‖SchwartzMap.fderivCLM ℂ G q‖ ≤ A₁ := by simpa only [hqr] using h₁ q
  have hA₂ : r^(k+2) * ‖SchwartzMap.fderivCLM ℂ (SchwartzMap.fderivCLM ℂ G) q‖ ≤ A₂ := by
    simpa only [hqr] using h₂ q
  have hD₀ : 0 ≤ D := by linarith
  refine ⟨hA₀.trans (by nlinarith [mul_nonneg hD₀ ha₁.le, mul_nonneg (sq_nonneg D) ha₂.le]), ?_, ?_⟩
  · rw [coneD_onCone G i hξ]
    calc
      _ ≤ r^(k+1) * (‖SchwartzMap.fderivCLM ℂ G q‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ A₁ * D := by
        rw [← mul_assoc]
        exact mul_le_mul hA₁ hv' (norm_nonneg _) ha₁.le
      _ ≤ _ := by nlinarith [mul_nonneg hD₀ ha₁.le, mul_nonneg (sq_nonneg D) ha₂.le]
  · rw [coneD₂_onCone G i hξ]
    let L := SchwartzMap.fderivCLM ℂ G q
    let L₂ := SchwartzMap.fderivCLM ℂ (SchwartzMap.fderivCLM ℂ G) q
    have ha : r^(k+2) * ‖L w‖ ≤ A₁ * D := by
      calc
        _ ≤ r^(k+2) * (‖L‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ = (r^(k+1) * ‖L‖) * (r * ‖w‖) := by
          rw [show k+2 = (k+1)+1 by omega, pow_succ]
          ring
        _ ≤ _ := mul_le_mul hA₁ hw' (by positivity) ha₁.le
    have hb : r^(k+2) * ‖L₂ v v‖ ≤ A₂ * D^2 := by
      have hh : ‖L₂ v v‖ ≤ (‖L₂‖ * ‖v‖) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      calc
        _ ≤ r^(k+2) * ((‖L₂‖ * ‖v‖) * ‖v‖) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = (r^(k+2) * ‖L₂‖) * (‖v‖ * ‖v‖) := by ring
        _ ≤ _ := mul_le_mul hA₂ (by rw [pow_two]; gcongr) (by positivity) ha₂.le
    change r^(k+2) * ‖L w + L₂ v v‖ ≤ _
    calc
      _ ≤ r^(k+2) * (‖L w‖ + ‖L₂ v v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ A₁ * D + A₂ * D^2 := by rw [mul_add]; exact add_le_add ha hb
      _ ≤ _ := by nlinarith [mul_nonneg hD₀ ha₁.le]

private theorem coneD_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Axis) {f g : Space → E} {ξ : Space} (he : f =ᶠ[𝓝 ξ] g) :
    coneD i f =ᶠ[𝓝 ξ] coneD i g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with u hu
  exact coneD_eq_of_eventuallyEq i hu

private theorem coneD₂_mul_punctured (i : Axis) {a b : Space → ℂ}
    (ha : ∀ u ≠ 0, ContDiffAt ℝ ∞ a u) (hb : ∀ u ≠ 0, ContDiffAt ℝ ∞ b u)
    {ξ : Space} (hξ : ξ ≠ 0) :
    coneD i (coneD i (fun u => a u * b u)) ξ =
      coneD i (coneD i a) ξ * b ξ + 2 * coneD i a ξ * coneD i b ξ +
        a ξ * coneD i (coneD i b) ξ := by
  obtain ⟨n, hn⟩ := (annularCutoff_eventually_one hξ).exists
  let A := ft (truncateFourier a ha n).val
  let B := ft (truncateFourier b hb n).val
  have hA : (fun u => A u) =ᶠ[𝓝 ξ] a := by
    filter_upwards [hn] with u hu
    change ft (truncateFourier a ha n).val u = a u
    rw [ft_truncateFourier, hu, one_mul]
  have hB : (fun u => B u) =ᶠ[𝓝 ξ] b := by
    filter_upwards [hn] with u hu
    change ft (truncateFourier b hb n).val u = b u
    rw [ft_truncateFourier, hu, one_mul]
  have hAB : (fun u => A u * B u) =ᶠ[𝓝 ξ] (fun u => a u * b u) := hA.mul hB
  have hh := cutD₂_mul i (A.smooth ⊤) (B.smooth ⊤) ξ
  change coneD i (coneD i (fun u => A u * B u)) ξ =
    coneD i (coneD i (fun u => A u)) ξ * B ξ +
    2 * coneD i (fun u => A u) ξ * coneD i (fun u => B u) ξ +
    A ξ * coneD i (coneD i (fun u => B u)) ξ at hh
  rwa [(coneD_eventuallyEq i (coneD_eventuallyEq i hAB)).eq_of_nhds,
    (coneD_eventuallyEq i (coneD_eventuallyEq i hA)).eq_of_nhds,
    (coneD_eventuallyEq i (coneD_eventuallyEq i hB)).eq_of_nhds,
    (coneD_eventuallyEq i hA).eq_of_nhds, (coneD_eventuallyEq i hB).eq_of_nhds,
    hA.eq_of_nhds, hB.eq_of_nhds] at hh

/-- Three weighted Cartesian jet entries, without the extra r² multiplier
on the value used by the differential operator. -/
def ConeJet (f : Space → ℂ) (ξ : Space) (C : ℝ) : Prop :=
  ‖f ξ‖ ≤ C ∧ ∀ i, ‖ξ‖ * ‖coneD i f ξ‖ ≤ C ∧ ‖ξ‖^2 * ‖coneD i (coneD i f) ξ‖ ≤ C

theorem onCone_jet_decay (G : SpacetimeSchwartz) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ≠ 0, ConeJet (onCone G) ξ (C / ‖ξ‖^k) := by
  obtain ⟨C, hC, h⟩ := onCone_weighted_decay G k
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  have hr := norm_pos_iff.mpr hξ
  have hpow : 0 < ‖ξ‖^k := pow_pos hr _
  refine ⟨(le_div_iff₀' hpow).2 (h x ξ hξ).1, fun i => ⟨?_, ?_⟩⟩
  · apply (le_div_iff₀' hpow).2
    rw [← mul_assoc, ← pow_succ]
    exact (h i ξ hξ).2.1
  · apply (le_div_iff₀' hpow).2
    rw [← mul_assoc, ← pow_add]
    exact (h i ξ hξ).2.2

private theorem coneJet_mono {f : Space → ℂ} {ξ : Space} {B C : ℝ}
    (h : ConeJet f ξ B) (hle : B ≤ C) : ConeJet f ξ C :=
  ⟨h.1.trans hle, fun i => ⟨(h.2 i).1.trans hle, (h.2 i).2.trans hle⟩⟩

private theorem coneJet_mul {a b : Space → ℂ}
    (ha : ∀ u ≠ 0, ContDiffAt ℝ ∞ a u) (hb : ∀ u ≠ 0, ContDiffAt ℝ ∞ b u)
    {ξ : Space} (hξ : ξ ≠ 0) {A B : ℝ}
    (hA : ConeJet a ξ A) (hB : ConeJet b ξ B) :
    ConeJet (fun u => a u * b u) ξ (4 * A * B) := by
  let r := ‖ξ‖
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA.1
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB.1
  have hAB : 0 ≤ A * B := mul_nonneg hA₀ hB₀
  refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
  · change ‖a ξ * b ξ‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hA.1 hB.1 (norm_nonneg _) hA₀).trans (by nlinarith)
  · change r * ‖cutD i (fun u => a u * b u) ξ‖ ≤ _
    rw [cutD_mul i ((ha ξ hξ).differentiableAt (by simp)) ((hb ξ hξ).differentiableAt (by simp))]
    change r * ‖coneD i a ξ * b ξ + a ξ * coneD i b ξ‖ ≤ _
    calc
      _ ≤ r * (‖coneD i a ξ * b ξ‖ + ‖a ξ * coneD i b ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = (r * ‖coneD i a ξ‖) * ‖b ξ‖ + ‖a ξ‖ * (r * ‖coneD i b ξ‖) := by
        simp only [norm_mul]
        ring
      _ ≤ A * B + A * B :=
        add_le_add (mul_le_mul (hA.2 i).1 hB.1 (norm_nonneg _) hA₀)
          (mul_le_mul hA.1 (hB.2 i).1 (by positivity) hA₀)
      _ ≤ _ := by nlinarith
  · change r^2 * ‖coneD i (coneD i (fun u => a u * b u)) ξ‖ ≤ _
    rw [coneD₂_mul_punctured i ha hb hξ]
    calc
      _ ≤ r^2 * (‖coneD i (coneD i a) ξ * b ξ‖ + ‖2 * coneD i a ξ * coneD i b ξ‖ +
          ‖a ξ * coneD i (coneD i b) ξ‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) (by positivity)
      _ = (r^2 * ‖coneD i (coneD i a) ξ‖) * ‖b ξ‖ +
          2 * ((r * ‖coneD i a ξ‖) * (r * ‖coneD i b ξ‖)) +
          ‖a ξ‖ * (r^2 * ‖coneD i (coneD i b) ξ‖) := by
        simp only [norm_mul, Complex.norm_two]
        ring
      _ ≤ A*B + 2*(A*B) + A*B := by
        exact add_le_add
          (add_le_add (mul_le_mul (hA.2 i).2 hB.1 (norm_nonneg _) hA₀)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (hA.2 i).1 (hB.2 i).1 (by positivity) hA₀) (by norm_num)))
          (mul_le_mul hA.1 (hB.2 i).2 (by positivity) hA₀)
      _ = _ := by ring

/-- A degree-one angular coefficient times a massless cone restriction has
exactly the endpoint jet rates used in FourierCutoffBounds. -/
theorem masslessTerm_endpoint_jets (a : Space → ℂ) (ha : RayDegree 1 a)
    (hs : ∀ u ≠ 0, ContDiffAt ℝ ∞ a u) (G : SpacetimeSchwartz) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ ξ ≠ 0, ‖ξ‖ ≤ 1 → WeightedJet (fun u => a u * onCone G u) ξ (A * ‖ξ‖)) ∧
      (∀ ξ : Space, 1 ≤ ‖ξ‖ → WeightedJet (fun u => a u * onCone G u) ξ (A / ‖ξ‖^2)) := by
  obtain ⟨D, hD, hd⟩ := rayDegree_jet_bounds ha hs
  obtain ⟨B, hB, hb⟩ := onCone_jet_decay G 0
  obtain ⟨C, hC, hc⟩ := onCone_jet_decay G 5
  let A := 4 * D * max B C
  have hA : 0 ≤ A := by dsimp [A]; have := le_max_left B C; positivity
  have hod (ξ : Space) (hξ : ξ ≠ 0) : ConeJet a ξ (D * ‖ξ‖) :=
    ⟨by simpa using (hd x ξ hξ).1, fun i => by simpa using (hd i ξ hξ).2⟩
  refine ⟨A, hA, ?_, ?_⟩
  · intro ξ hξ hr
    have hz : ConeJet (onCone G) ξ (max B C) :=
      coneJet_mono (by simpa using hb ξ hξ) (le_max_left _ _)
    have hp := coneJet_mul hs (fun _ => onCone_smoothAt G) hξ (hod ξ hξ) hz
    have hp' : ConeJet (fun u => a u * onCone G u) ξ (A * ‖ξ‖) := by
      convert hp using 1
      dsimp [A]
      ring
    refine ⟨hp'.1, ?_, hp'.2⟩
    have hr' : ‖ξ‖^2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans hp'.1
  · intro ξ hr
    have hr' : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hr
    have hξ : ξ ≠ 0 := norm_pos_iff.mp hr'
    have hz := coneJet_mono (hc ξ hξ)
      (div_le_div_of_nonneg_right (le_max_right B C) (pow_nonneg hr'.le _))
    have hp := coneJet_mul hs (fun _ => onCone_smoothAt G) hξ (hod ξ hξ) hz
    have hp' : ConeJet (fun u => a u * onCone G u) ξ (A / ‖ξ‖^4) := by
      convert hp using 1
      dsimp [A]
      field_simp [hr'.ne']
    have hr4 : ‖ξ‖^2 ≤ ‖ξ‖^4 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hr)
    have hp'' := coneJet_mono hp' (div_le_div_of_nonneg_left hA (pow_pos hr' _) hr4)
    refine ⟨hp''.1, ?_, hp''.2⟩
    calc
      _ ≤ ‖ξ‖^2 * (A / ‖ξ‖^4) := mul_le_mul_of_nonneg_left hp'.1 (sq_nonneg _)
      _ = _ := by field_simp [hr'.ne']

private theorem coneD_add (i : Axis) {a b : Space → ℂ} {ξ : Space}
    (ha : DifferentiableAt ℝ a ξ) (hb : DifferentiableAt ℝ b ξ) :
    coneD i (fun u => a u + b u) ξ = coneD i a ξ + coneD i b ξ := by
  change fderiv ℝ (a + b) ξ (basis i) = _
  rw [fderiv_add ha hb, ContinuousLinearMap.add_apply]
  rfl

private theorem weightedJet_add {a b : Space → ℂ}
    (ha : ∀ u ≠ 0, ContDiffAt ℝ ∞ a u) (hb : ∀ u ≠ 0, ContDiffAt ℝ ∞ b u)
    {ξ : Space} (hξ : ξ ≠ 0) {A B : ℝ}
    (hA : WeightedJet a ξ A) (hB : WeightedJet b ξ B) :
    WeightedJet (fun u => a u + b u) ξ (A + B) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hA.1 hB.1), ?_, fun i => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ ‖ξ‖^2 * (‖a ξ‖ + ‖b ξ‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ _ := by rw [mul_add]; exact add_le_add hA.2.1 hB.2.1
  · change ‖ξ‖ * ‖coneD i (fun u => a u + b u) ξ‖ ≤ _
    rw [coneD_add i ((ha ξ hξ).differentiableAt (by simp)) ((hb ξ hξ).differentiableAt (by simp))]
    calc
      _ ≤ ‖ξ‖ * (‖coneD i a ξ‖ + ‖coneD i b ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hA.2.2 i).1 (hB.2.2 i).1
  · have he : coneD i (fun u => a u + b u) =ᶠ[𝓝 ξ] (fun u => coneD i a u + coneD i b u) := by
      filter_upwards [nonzero_nhds hξ] with u hu
      exact coneD_add i ((ha u hu).differentiableAt (by simp)) ((hb u hu).differentiableAt (by simp))
    change ‖ξ‖^2 * ‖coneD i (coneD i (fun u => a u + b u)) ξ‖ ≤ _
    rw [coneD_eq_of_eventuallyEq i he,
      coneD_add i ((coneD_smoothAt (ha ξ hξ) i).differentiableAt (by simp))
        ((coneD_smoothAt (hb ξ hξ) i).differentiableAt (by simp))]
    calc
      _ ≤ ‖ξ‖^2 * (‖coneD i (coneD i a) ξ‖ + ‖coneD i (coneD i b) ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hA.2.2 i).2 (hB.2.2 i).2

/-- One scalar component of a degree-one coefficient times a restricted
Fourier transform. A finite sum covers the tensor contractions. -/
structure MasslessTerm where
  coeff : Space → ℂ
  degree : RayDegree 1 coeff
  smooth : ∀ ξ ≠ 0, ContDiffAt ℝ ∞ coeff ξ
  profile : SpacetimeSchwartz

def sumMasslessTerms (terms : List MasslessTerm) (ξ : Space) : ℂ :=
  (terms.map (fun t => t.coeff ξ * onCone t.profile ξ)).sum

private theorem sumMasslessTerms_smooth (terms : List MasslessTerm) {ξ : Space} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (sumMasslessTerms terms) ξ := by
  induction terms with
  | nil => exact contDiffAt_const
  | cons t ts ih =>
    exact ((t.smooth ξ hξ).mul (onCone_smoothAt t.profile hξ)).add ih

theorem sumMasslessTerms_endpoint_jets (terms : List MasslessTerm) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ ξ ≠ 0, ‖ξ‖ ≤ 1 → WeightedJet (sumMasslessTerms terms) ξ (A * ‖ξ‖)) ∧
      (∀ ξ : Space, 1 ≤ ‖ξ‖ → WeightedJet (sumMasslessTerms terms) ξ (A / ‖ξ‖^2)) := by
  induction terms with
  | nil =>
    have hz : sumMasslessTerms [] = (fun _ => 0) := rfl
    have hd (i : Axis) : cutD i (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun ξ => by simp [cutD]
    refine ⟨0, le_rfl, fun ξ _ _ => ?_, fun ξ _ => ?_⟩ <;>
      simp [hz, WeightedJet, hd]
  | cons t ts ih =>
    obtain ⟨A, ha, hAn, hAf⟩ := masslessTerm_endpoint_jets t.coeff t.degree t.smooth t.profile
    obtain ⟨B, hb, hBn, hBf⟩ := ih
    have hs (u : Space) (hu : u ≠ 0) :
        ContDiffAt ℝ ∞ (fun z => t.coeff z * onCone t.profile z) u :=
      (t.smooth u hu).mul (onCone_smoothAt t.profile hu)
    refine ⟨A + B, add_nonneg ha hb, ?_, ?_⟩
    · intro ξ hξ hn
      rw [add_mul]
      exact weightedJet_add hs (fun _ => sumMasslessTerms_smooth ts) hξ (hAn ξ hξ hn) (hBn ξ hξ hn)
    · intro ξ hf
      have hξ := norm_pos_iff.mp (zero_lt_one.trans_le hf)
      rw [add_div]
      exact weightedJet_add hs (fun _ => sumMasslessTerms_smooth ts) hξ (hAf ξ hf) (hBf ξ hf)

/-- Accept a concrete expansion of the projected half-power into
massless terms, rather than assuming the endpoint rate inequalities. -/
theorem massless_graph_approx (R : ℝ) (hR : R ≠ 0) (F : Space → Tensor ℂ)
    (hF : ∀ i j ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ (fun u => F u i j) ξ)
    (hInput : ∀ i j, MemLp (fun ξ => F ξ i j) 2 volume)
    (hSym : ∀ ξ i j, F ξ i j = F ξ j i)
    (hTT : ∀ ξ i j, project (unitDirection ξ) (F ξ) i j = F ξ i j)
    (terms : Axis → Axis → List MasslessTerm)
    (hExp : ∀ a b ξ, weightedProfile F ξ a b = sumMasslessTerms (terms a b) ξ) :
    ∃ (T : ℕ → CoreTensor) (hY : ∀ i j, MemLp (fun ξ => kFourierExpr R F ξ i j) 2 volume),
      (∀ n, TT (pack (T n)).val) ∧
      Tendsto (fun n => (coreFourierL2 (T n), coreFourierL2 (kCore R hR (T n)))) atTop
        (𝓝 (WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hInput i j).toLp (fun ξ => F ξ i j))),
          WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => (hY i j).toLp (fun ξ => kFourierExpr R F ξ i j))))) := by
  choose C hC hn hf using fun a b => sumMasslessTerms_endpoint_jets (terms a b)
  let A := ∑ a : Axis, ∑ b : Axis, C a b
  have hA (a b : Axis) : C a b ≤ A :=
    (Finset.single_le_sum (f := fun b => C a b) (fun b _ => hC a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, C a b)
        (fun a _ => Finset.sum_nonneg (fun b _ => hC a b)) (Finset.mem_univ a))
  have hmono {f : Space → ℂ} {ξ : Space} {B B' : ℝ} (hj : WeightedJet f ξ B) (h : B ≤ B') :
      WeightedJet f ξ B' :=
    ⟨hj.1.trans h, hj.2.1.trans h, fun i => ⟨(hj.2.2 i).1.trans h, (hj.2.2 i).2.trans h⟩⟩
  apply kCore_graph_approx_of_rates R hR F hF hInput hSym hTT ((hC x x).trans (hA x x))
  · intro ξ hξ hle a b
    simp only [hExp]
    exact hmono (hn a b ξ hξ hle) (mul_le_mul_of_nonneg_right (hA a b) (norm_nonneg _))
  · intro ξ hle a b
    simp only [hExp]
    exact hmono (hf a b ξ hle) (div_le_div_of_nonneg_right (hA a b) (sq_nonneg _))

#print axioms rayDegree_jet_bounds
#print axioms onCone_weighted_decay
#print axioms masslessTerm_endpoint_jets
#print axioms massless_graph_approx

end Graviton.SchwartzFourier
