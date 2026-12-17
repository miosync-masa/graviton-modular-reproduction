import Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The common compact Fourier support stays away from the origin. The pointwise
projector is smooth off the origin and acts on zero input on a neighborhood of
the origin. No choice of cutoff, and no distributional extension, is needed.
-/

noncomputable section

open scoped SchwartzMap ContDiff Topology RealInnerProductSpace
open Filter Set

namespace Graviton.SchwartzFourier

/-- The components have a common compact support disjoint from zero. -/
def Annular (T : STensor) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ 0 ∉ K ∧ ∀ i j ξ, ξ ∉ K → T i j ξ = 0

abbrev FourierCore := {T : STensor // Annular T}

def evalTensor (T : STensor) (ξ : Space) : Tensor ℂ := fun i j => T i j ξ

def mode (T : STensor) (i j : Axis) (ξ : Space) : ℂ :=
  project (unitDirection ξ) (evalTensor T ξ) i j

theorem mode_zero_of_outside {T : STensor} {K : Set Space}
    (h : ∀ i j ξ, ξ ∉ K → T i j ξ = 0) {ξ : Space} (hξ : ξ ∉ K) (i j : Axis) :
    mode T i j ξ = 0 := by
  simp [mode, project, col, row, scalar, tr, dot, sum3, evalTensor, h _ _ ξ hξ]

theorem unitDirection_smoothAt (ξ : Space) (hξ : ξ ≠ 0) (i : Axis) :
    ContDiffAt ℝ ∞ (fun x : Space => unitDirection x i) ξ := by
  have hc : ContDiff ℝ ∞ (fun x : Space => x (index i)) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) (index i)).contDiff
  have hn : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖) ξ := contDiffAt_norm ℝ hξ
  have hc' : ContDiffAt ℝ ∞ (fun x : Space => (x (index i) : ℂ)) ξ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hc.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun x : Space => (‖x‖ : ℝ)⁻¹) ξ :=
    hn.inv (norm_ne_zero_iff.mpr hξ)
  have hi' : ContDiffAt ℝ ∞ (fun x : Space => ((‖x‖⁻¹ : ℝ) : ℂ)) ξ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hi
  simpa only [unitDirection, div_eq_mul_inv, Complex.ofReal_inv] using hc'.mul hi'

theorem mode_smoothAt_of_ne (T : STensor) (i j : Axis) {ξ : Space} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (mode T i j) ξ := by
  have hn (k : Axis) : ContDiffAt ℝ ∞ (fun x : Space => unitDirection x k) ξ :=
    unitDirection_smoothAt ξ hξ k
  have ht (a b : Axis) : ContDiffAt ℝ ∞ (fun x : Space => evalTensor T x a b) ξ :=
    ((T a b).smooth ⊤).contDiffAt
  have hr (a : Axis) :
      ContDiffAt ℝ ∞ (fun x => row (evalTensor T x) (unitDirection x) a) ξ := by
    simp only [row, dot, sum3]
    exact (((ht a .x).mul (hn .x)).add ((ht a .y).mul (hn .y))).add ((ht a .z).mul (hn .z))
  have hc (a : Axis) :
      ContDiffAt ℝ ∞ (fun x => col (evalTensor T x) (unitDirection x) a) ξ := by
    simp only [col, dot, sum3]
    exact (((ht .x a).mul (hn .x)).add ((ht .y a).mul (hn .y))).add ((ht .z a).mul (hn .z))
  have hs : ContDiffAt ℝ ∞ (fun x => scalar (evalTensor T x) (unitDirection x)) ξ := by
    simp only [scalar, dot, sum3]
    fun_prop
  have ht' : ContDiffAt ℝ ∞ (fun x => tr (evalTensor T x)) ξ := by
    simp only [tr, sum3]
    exact ((ht .x .x).add (ht .y .y)).add (ht .z .z)
  unfold mode project
  fun_prop

theorem mode_smooth {T : STensor} (hT : Annular T) (i j : Axis) :
    ContDiff ℝ ∞ (mode T i j) := by
  rcases hT with ⟨K, hk, hzero, hT⟩
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hev : ∀ᶠ x : Space in 𝓝 0, x ∉ K :=
      hk.isClosed.isOpen_compl.mem_nhds hzero
    have he : mode T i j =ᶠ[𝓝 0] fun _ : Space => (0 : ℂ) :=
      hev.mono (fun _ h => mode_zero_of_outside hT h i j)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact mode_smoothAt_of_ne T i j hξ

theorem mode_hasCompactSupport {T : STensor} (hT : Annular T) (i j : Axis) :
    HasCompactSupport (mode T i j) := by
  rcases hT with ⟨K, hk, _, hT⟩
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro ξ hξ
  by_contra hn
  exact hξ (mode_zero_of_outside hT hn i j)

/-- The singular-at-zero symbol now defines a genuine Schwartz tensor on the
annular Fourier core. Its output stays in the same witnessed compact set. -/
def projectFourier (T : FourierCore) : FourierCore := by
  let U : STensor := fun i j => (mode_hasCompactSupport T.property i j).toSchwartzMap
    (mode_smooth T.property i j)
  refine ⟨U, ?_⟩
  obtain ⟨K, hk, hzero, hT⟩ := T.property
  exact ⟨K, hk, hzero, fun i j ξ hξ => mode_zero_of_outside hT hξ i j⟩

@[simp] theorem projectFourier_apply (T : FourierCore) (i j : Axis) (ξ : Space) :
    (projectFourier T).val i j ξ = mode T.val i j ξ := rfl

def fourierComponents (T : STensor) : STensor := fun i j => ft (T i j)

def inverseComponents (T : STensor) : STensor :=
  fun i j => (SchwartzMap.fourierTransformCLE ℂ).symm (T i j)

@[simp] theorem fourier_inverse (T : STensor) :
    fourierComponents (inverseComponents T) = T := by
  funext i j
  exact (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply (T i j)

theorem fourierComponents_injective : Function.Injective fourierComponents := by
  intro T U h
  funext i j
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  exact congrFun (congrFun h i) j

/-- Position-space tensors with a compact Fourier support not meeting zero. -/
abbrev PositionCore := {T : STensor // Annular (fourierComponents T)}

def projectPosition (T : PositionCore) : PositionCore := by
  let Z := projectFourier ⟨fourierComponents T.val, T.property⟩
  refine ⟨inverseComponents Z.val, ?_⟩
  rw [fourier_inverse]
  exact Z.property

@[simp] theorem projectPosition_symbol (T : PositionCore) (i j : Axis) (ξ : Space) :
    ftTensor (projectPosition T).val ξ i j =
      project (unitDirection ξ) (ftTensor T.val ξ) i j := by
  change fourierComponents (inverseComponents
    (projectFourier ⟨fourierComponents T.val, T.property⟩).val) i j ξ = _
  rw [fourier_inverse, projectFourier_apply]
  rfl

private theorem core_zero_at_origin (T : PositionCore) (i j : Axis) :
    ftTensor T.val 0 i j = 0 := by
  obtain ⟨K, _, hzero, hT⟩ := T.property
  exact hT i j 0 hzero

/-- An actual negative Laplacian on the core; no support is created by
multiplication by its scalar Fourier symbol. -/
def coreNegativeLap (T : PositionCore) : PositionCore := by
  refine ⟨negativeLap T.val, ?_⟩
  obtain ⟨K, hk, hzero, hT⟩ := T.property
  refine ⟨K, hk, hzero, ?_⟩
  intro i j ξ hξ
  change ftTensor (negativeLap T.val) ξ i j = 0
  rw [ft_negativeLap, show ftTensor T.val ξ i j = 0 from hT i j ξ hξ, mul_zero]

/-- The operator equality, on the actual compact-frequency Schwartz core. -/
theorem projectPosition_negativeLap (T : PositionCore) :
    projectPosition (coreNegativeLap T) = coreNegativeLap (projectPosition T) := by
  apply Subtype.ext
  apply fourierComponents_injective
  funext i j
  apply SchwartzMap.ext
  intro ξ
  change ftTensor (projectPosition (coreNegativeLap T)).val ξ i j =
    ftTensor (negativeLap (projectPosition T).val) ξ i j
  rw [projectPosition_symbol, ft_negativeLap, projectPosition_symbol]
  exact project_ft_negativeLap T.val ξ (unitDirection ξ) i j

/-- The position-space projector fixes the TT core. -/
theorem projectPosition_fixes (T : PositionCore) (hT : TT T.val) :
    projectPosition T = T := by
  apply Subtype.ext
  apply fourierComponents_injective
  funext i j
  apply SchwartzMap.ext
  intro ξ
  change ftTensor (projectPosition T).val ξ i j = ftTensor T.val ξ i j
  by_cases hξ : ξ = 0
  · subst ξ
    rw [core_zero_at_origin, core_zero_at_origin]
  · rw [projectPosition_symbol]
    exact project_ft_TT T.val ξ hξ hT i j

/-- The position-space projector kills every symmetric gradient in its domain. -/
theorem projectPosition_killsGrad (w : Vec SMap) (hw : Annular (fourierComponents (gradSym w))) :
    (projectPosition ⟨gradSym w, hw⟩).val = fun _ _ => 0 := by
  apply fourierComponents_injective
  funext i j
  apply SchwartzMap.ext
  intro ξ
  change ftTensor (projectPosition ⟨gradSym w, hw⟩).val ξ i j = ft (0 : SMap) ξ
  rw [map_zero, SchwartzMap.zero_apply]
  by_cases hξ : ξ = 0
  · subst ξ
    exact core_zero_at_origin _ i j
  · rw [projectPosition_symbol]
    exact project_ft_grad_zero w ξ hξ i j

#print axioms projectFourier
#print axioms projectPosition
#print axioms projectPosition_negativeLap
#print axioms projectPosition_fixes
#print axioms projectPosition_killsGrad


private theorem ft_divergence_symbol (T : STensor) (ξ : Space) (hξ : ξ ≠ 0) (j : Axis) :
    ft (divergence T j) ξ =
      frequencyScale ξ * col (ftTensor T ξ) (unitDirection ξ) j := by
  simp only [divergence, map_add, SchwartzMap.add_apply, partialD, ft_directional,
    normalized_symbol ξ hξ, col, dot, sum3, ftTensor]
  ring

private theorem ft_trace_symbol (T : STensor) (ξ : Space) :
    ft (stressTrace T) ξ = tr (ftTensor T ξ) := by
  simp only [stressTrace, map_add, SchwartzMap.add_apply, tr, sum3, ftTensor]

private theorem ft_injective : Function.Injective ft :=
  (SchwartzMap.fourierTransformCLE ℂ).injective

theorem projectPosition_range_TT (T : PositionCore) (hs : ∀ i j, T.val i j = T.val j i) :
    TT (projectPosition T).val := by
  let Z := projectPosition T
  have hsym (ξ : Space) (i j : Axis) : ftTensor Z.val ξ i j = ftTensor Z.val ξ j i := by
    simp only [Z, projectPosition_symbol]
    apply project_symmetric
    intro a b
    simp only [ftTensor, hs a b]
  have hmode (ξ : Space) : ftTensor Z.val ξ =
      project (unitDirection ξ) (ftTensor T.val ξ) := by
    funext i j
    exact projectPosition_symbol T i j ξ
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply ft_injective
    apply SchwartzMap.ext
    intro ξ
    exact hsym ξ i j
  · intro j
    apply ft_injective
    apply SchwartzMap.ext
    intro ξ
    rw [map_zero, SchwartzMap.zero_apply]
    by_cases hξ : ξ = 0
    · subst ξ
      -- The derivative symbol vanishes at zero without normalizing it.
      simp only [divergence, map_add, SchwartzMap.add_apply, partialD, ft_directional,
        symbol, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    · rw [ft_divergence_symbol Z.val ξ hξ j]
      have he : col (ftTensor Z.val ξ) (unitDirection ξ) j =
          row (ftTensor Z.val ξ) (unitDirection ξ) j := by
        change
          ftTensor Z.val ξ .x j * unitDirection ξ .x +
            ftTensor Z.val ξ .y j * unitDirection ξ .y +
            ftTensor Z.val ξ .z j * unitDirection ξ .z =
          ftTensor Z.val ξ j .x * unitDirection ξ .x +
            ftTensor Z.val ξ j .y * unitDirection ξ .y +
            ftTensor Z.val ξ j .z * unitDirection ξ .z
        rw [hsym ξ .x j, hsym ξ .y j, hsym ξ .z j]
      rw [he, hmode ξ, project_transverse _ _ (unitDirection_unit ξ hξ), mul_zero]
  · apply ft_injective
    apply SchwartzMap.ext
    intro ξ
    rw [map_zero, SchwartzMap.zero_apply, ft_trace_symbol]
    by_cases hξ : ξ = 0
    · subst ξ
      simp only [tr, sum3]
      rw [core_zero_at_origin (projectPosition T) .x .x,
        core_zero_at_origin (projectPosition T) .y .y,
        core_zero_at_origin (projectPosition T) .z .z, add_zero, add_zero]
    · rw [hmode ξ, project_trace _ _ (unitDirection_unit ξ hξ)]

theorem projectPosition_idempotent (T : PositionCore)
    (hs : ∀ i j, T.val i j = T.val j i) :
    projectPosition (projectPosition T) = projectPosition T :=
  projectPosition_fixes _ (projectPosition_range_TT T hs)

#print axioms projectPosition_range_TT
#print axioms projectPosition_idempotent


/-- The core is a complex submodule, not just a family of support witnesses. -/
def positionSubmodule : Submodule ℂ STensor where
  carrier := {T | Annular (fourierComponents T)}
  zero_mem' := by
    refine ⟨∅, isCompact_empty, Set.notMem_empty _, ?_⟩
    intro i j ξ _
    simp [fourierComponents]
  add_mem' := by
    rintro T U ⟨K, hk, hz, hT⟩ ⟨L, hl, hw, hU⟩
    refine ⟨K ∪ L, hk.union hl, ?_, ?_⟩
    · exact fun h => h.elim hz hw
    · intro i j ξ hξ
      have h1 : ξ ∉ K := fun h => hξ (Or.inl h)
      have h2 : ξ ∉ L := fun h => hξ (Or.inr h)
      change ft (T i j + U i j) ξ = 0
      rw [map_add, SchwartzMap.add_apply]
      change fourierComponents T i j ξ + fourierComponents U i j ξ = 0
      rw [hT i j ξ h1, hU i j ξ h2, add_zero]
  smul_mem' := by
    rintro c T ⟨K, hk, hz, hT⟩
    refine ⟨K, hk, hz, ?_⟩
    intro i j ξ hξ
    change ft (c • T i j) ξ = 0
    rw [map_smul, SchwartzMap.smul_apply]
    change c • fourierComponents T i j ξ = 0
    rw [hT i j ξ hξ, smul_zero]

private theorem project_smul (n : Vec ℂ) (T : Tensor ℂ) (c : ℂ) (i j : Axis) :
    project n (fun a b => c * T a b) i j = c * project n T i j := by
  simp only [project, tr, scalar, col, row, dot, sum3]
  ring

/-- The annular-core projector as a complex linear endomorphism. -/
def projectPositionLinear : positionSubmodule →ₗ[ℂ] positionSubmodule where
  toFun := projectPosition
  map_add' := by
    intro T U
    apply Subtype.ext
    apply fourierComponents_injective
    funext i j
    apply SchwartzMap.ext
    intro ξ
    have hf : ftTensor ((T + U : positionSubmodule).val) ξ =
        fun a b => ftTensor T.val ξ a b + ftTensor U.val ξ a b := by
      funext a b
      change ft (T.val a b + U.val a b) ξ = _
      rw [map_add, SchwartzMap.add_apply]
      rfl
    change ftTensor (projectPosition (T + U : positionSubmodule)).val ξ i j =
      (ft ((projectPosition T).val i j + (projectPosition U).val i j)) ξ
    rw [projectPosition_symbol, hf, project_add, map_add, SchwartzMap.add_apply]
    change _ = ftTensor (projectPosition T).val ξ i j +
      ftTensor (projectPosition U).val ξ i j
    rw [projectPosition_symbol, projectPosition_symbol]
  map_smul' := by
    intro c T
    apply Subtype.ext
    apply fourierComponents_injective
    funext i j
    apply SchwartzMap.ext
    intro ξ
    have hf : ftTensor ((c • T : positionSubmodule).val) ξ =
        fun a b => c * ftTensor T.val ξ a b := by
      funext a b
      change ft (c • T.val a b) ξ = _
      rw [map_smul, SchwartzMap.smul_apply]
      rfl
    change ftTensor (projectPosition (c • T : positionSubmodule)).val ξ i j =
      (ft (c • (projectPosition T).val i j)) ξ
    rw [projectPosition_symbol, hf, project_smul, map_smul, SchwartzMap.smul_apply]
    change _ = c * ftTensor (projectPosition T).val ξ i j
    rw [projectPosition_symbol]

#print axioms projectPositionLinear


/-- Upgrade equality with a TT representative modulo a symmetric gradient
from every Fourier mode to equality of tensors in position space. -/
theorem projectPosition_of_tt_minus_grad (X T : PositionCore) (w : Vec SMap)
    (hT : TT T.val) (hDecomp : ∀ i j, X.val i j + gradSym w i j = T.val i j) :
    projectPosition X = T := by
  apply Subtype.ext
  apply fourierComponents_injective
  funext i j
  apply SchwartzMap.ext
  intro ξ
  change ftTensor (projectPosition X).val ξ i j = ftTensor T.val ξ i j
  by_cases hξ : ξ = 0
  · subst ξ
    rw [core_zero_at_origin, core_zero_at_origin]
  · rw [projectPosition_symbol]
    exact ft_project_of_tt_minus_grad X.val T.val w hT hDecomp ξ hξ i j

/-- Given a Schwartz-core realization of the product/gradient decomposition,
the electric identity has the Laplacian *outside* the actual projector.
No concrete quadratic-lapse realization is assumed proven in this file. -/
theorem electric_operator_of_decomposition (NT rhs : PositionCore) (w : Vec SMap)
    (hTT : TT rhs.val)
    (hDecomp : ∀ i j, negativeLap NT.val i j + gradSym w i j = rhs.val i j) :
    coreNegativeLap (projectPosition NT) = rhs := by
  rw [← projectPosition_negativeLap]
  exact projectPosition_of_tt_minus_grad (coreNegativeLap NT) rhs w hTT hDecomp

#print axioms projectPosition_of_tt_minus_grad
#print axioms electric_operator_of_decomposition

end Graviton.SchwartzFourier
