import WeylParameter
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! A densely-defined symmetric radial Schrödinger operator in the actual
complex L² space of the open half-line. Its adjoint and closure are
Mathlib's unbounded-operator constructions. -/
noncomputable section

open Set MeasureTheory Complex Filter
open scoped SchwartzMap ContDiff Topology ENNReal ComplexConjugate

namespace Graviton.Radial.Operator

abbrev SMap := 𝓢(ℝ, ℂ)
def halfMeasure : Measure ℝ := volume.restrict (Ioi 0)
abbrev HalfL2 := Lp ℂ 2 halfMeasure

private instance : halfMeasure.HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := (inferInstance : (volume : Measure ℝ).HasTemperateGrowth).exists_integrable
  exact ⟨⟨n, hn.mono_measure Measure.restrict_le_self⟩⟩

private instance : IsLocallyFiniteMeasure halfMeasure := by
  unfold halfMeasure
  infer_instance

/-- The globally smooth zero extensions of compactly supported smooth
functions on (0,∞), expressed as a submodule of Schwartz functions. -/
def testSubmodule : Submodule ℂ SMap where
  carrier := {f | ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioi 0 ∧ ∀ x ∉ K, f x = 0}
  zero_mem' := ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨K, hk, hkp, hf⟩ ⟨L, hl, hlp, hg⟩
    refine ⟨K ∪ L, hk.union hl, union_subset hkp hlp, fun x hx => ?_⟩
    simp only [SchwartzMap.add_apply, hf x (fun h => hx (Or.inl h)),
      hg x (fun h => hx (Or.inr h)), add_zero]
  smul_mem' := by
    rintro c f ⟨K, hk, hkp, hf⟩
    exact ⟨K, hk, hkp, fun x hx => by rw [SchwartzMap.smul_apply, hf x hx, smul_zero]⟩

abbrev Test := ↥testSubmodule

private theorem test_compact (f : Test) : HasCompactSupport (f.val : ℝ → ℂ) := by
  obtain ⟨K, hk, _, hf⟩ := f.property
  exact hk.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra h; exact hx (hf x h)) hk.isClosed)

private theorem test_zero_nonpos (f : Test) {x : ℝ} (hx : x ∉ Ioi 0) : f.val x = 0 := by
  obtain ⟨K, _, hkp, hf⟩ := f.property
  exact hf x (fun h => hx (hkp h))

/-- A derivative does not enlarge the compact support. -/
def dTest (f : Test) : Test := by
  refine ⟨SchwartzMap.derivCLM ℂ f.val, ?_⟩
  obtain ⟨K, hk, hkp, hf⟩ := f.property
  refine ⟨K, hk, hkp, fun x hx => ?_⟩
  have hts : tsupport (f.val : ℝ → ℂ) ⊆ K :=
    closure_minimal (fun y hy => by by_contra h; exact hy (hf y h)) hk.isClosed
  rw [SchwartzMap.derivCLM_apply, ← fderiv_deriv,
    fderiv_of_notMem_tsupport ℝ (fun h => hx (hts h)), ContinuousLinearMap.zero_apply]

def toHalfAll : SMap →L[ℂ] HalfL2 :=
  SchwartzMap.toLpCLM ℂ ℂ 2 halfMeasure

def toHalf : Test →ₗ[ℂ] HalfL2 :=
  toHalfAll.toLinearMap.comp testSubmodule.subtype

private theorem toHalf_ae (f : Test) :
    ((toHalf f : HalfL2) : ℝ → ℂ) =ᵐ[halfMeasure] f.val := by
  change (f.val.toLp 2 halfMeasure : ℝ → ℂ) =ᵐ[halfMeasure] f.val
  exact f.val.coeFn_toLp 2 halfMeasure

theorem toHalf_injective : Function.Injective toHalf := by
  intro f g h
  have ha : (f.val : ℝ → ℂ) =ᵐ[halfMeasure] g.val :=
    (toHalf_ae f).symm.trans (h ▸ toHalf_ae g)
  have he := MeasureTheory.Measure.eqOn_open_of_ae_eq ha isOpen_Ioi
    f.val.continuous.continuousOn g.val.continuous.continuousOn
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · exact he hx
  · rw [test_zero_nonpos f hx, test_zero_nonpos g hx]

private def potentialFun (V : ℝ → ℝ) (f : Test) (x : ℝ) : ℂ := (V x : ℂ) * f.val x

private theorem potential_compact (V : ℝ → ℝ) (f : Test) : HasCompactSupport (potentialFun V f) :=
  (test_compact f).mul_left

private theorem potential_smooth (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (f : Test) :
    ContDiff ℝ ∞ (potentialFun V f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hV x hx).contDiffAt (isOpen_Ioi.mem_nhds hx))).mul ((f.val.smooth ⊤).contDiffAt)
  · obtain ⟨K, hk, hkp, hf⟩ := f.property
    have hh : potentialFun V f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds (fun h => hx (hkp h))] with y hy
      simp only [potentialFun, hf y hy, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hh

private def potentialTest (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (f : Test) : Test := by
  refine ⟨(potential_compact V f).toSchwartzMap (potential_smooth V hV f), ?_⟩
  obtain ⟨K, hk, hkp, hf⟩ := f.property
  refine ⟨K, hk, hkp, fun x hx => ?_⟩
  change potentialFun V f x = 0
  simp only [potentialFun, hf x hx, mul_zero]

/-- The Schrödinger expression −f″ + Vf on the test core. -/
def testAction (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) : Test →ₗ[ℂ] Test where
  toFun f := -dTest (dTest f) + potentialTest V hV f
  map_add' f g := by
    apply Subtype.ext
    ext x
    change (-(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ (f.val + g.val))) x +
      (V x : ℂ) * (f.val + g.val) x) = _
    change _ = (-(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ f.val))) x + (V x : ℂ) * f.val x +
      ((-(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ g.val))) x + (V x : ℂ) * g.val x)
    simp only [map_add, SchwartzMap.add_apply, SchwartzMap.neg_apply]
    ring
  map_smul' c f := by
    apply Subtype.ext
    ext x
    change (-(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ (c • f.val)))) x +
      (V x : ℂ) * (c • f.val) x =
      c * ((-(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ f.val))) x + (V x : ℂ) * f.val x)
    simp only [map_smul, SchwartzMap.smul_apply, smul_eq_mul, SchwartzMap.neg_apply]
    ring

theorem testAction_apply (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (f : Test) (x : ℝ) :
    (testAction V hV f).val x = -deriv (deriv f.val) x + (V x : ℂ) * f.val x := by
  change -(SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ f.val)) x + _ = _
  rw [SchwartzMap.derivCLM_apply]
  congr 2

private theorem pair_integral (f g : Test) :
    inner ℂ (toHalf f) (toHalf g) = ∫ x, g.val x * conj (f.val x) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, g.val x * conj (f.val x) ∂halfMeasure := by
      apply integral_congr_ae
      filter_upwards [toHalf_ae f, toHalf_ae g] with x hf hg
      simp only [RCLike.inner_apply, hf, hg]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [test_zero_nonpos g hx, zero_mul])

private theorem integrable_product (f g : Test) : Integrable (fun x => conj (f.val x) * g.val x) := by
  have hc : Continuous (fun x => conj (f.val x) * g.val x) :=
    (continuous_conj.comp f.val.continuous).mul g.val.continuous
  exact hc.integrable_of_hasCompactSupport (test_compact g).mul_left

private theorem conjugate_deriv (f : SMap) (x : ℝ) :
    deriv (fun y => conj (f y)) x = conj (deriv f x) := by
  have h := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (f.differentiable x).hasDerivAt
  exact h.deriv

private theorem deriv_product_integral (f g : Test) :
    (∫ x, conj (f.val x) * deriv g.val x) =
      -∫ x, conj (deriv f.val x) * g.val x := by
  have hf : Differentiable ℝ (fun x => conj (f.val x)) :=
    (conjCLE : ℂ →L[ℝ] ℂ).differentiable.comp f.val.differentiable
  have h (t : ℝ) : fderiv ℝ (fun x => conj (f.val x)) t 1 =
      conj ((dTest f).val t) := by
    rw [fderiv_deriv, conjugate_deriv]
    exact (SchwartzMap.derivCLM_apply ℂ f.val t).symm ▸ rfl
  have hg (t : ℝ) : fderiv ℝ (g.val : ℝ → ℂ) t 1 = (dTest g).val t := by
    rw [fderiv_deriv]
    exact (SchwartzMap.derivCLM_apply ℂ g.val t).symm
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (1 : ℝ))
    (f := fun x => conj (f.val x)) (g := (g.val : ℝ → ℂ))
    (by simpa only [h] using integrable_product (dTest f) g)
    (by simpa only [hg] using integrable_product f (dTest g))
    (integrable_product f g) hf g.val.differentiable
  simpa only [h, hg, dTest, SchwartzMap.derivCLM_apply] using hh

/-- Green symmetry on the genuine compact test domain of the half-line. -/
theorem testAction_symmetric (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (f g : Test) :
    inner ℂ (toHalf (testAction V hV f)) (toHalf g) =
      inner ℂ (toHalf f) (toHalf (testAction V hV g)) := by
  rw [pair_integral, pair_integral]
  simp_rw [mul_comm _ (conj _)]
  simp only [testAction_apply, map_add, map_mul, map_neg, Complex.conj_ofReal,
    add_mul, mul_add, neg_mul, mul_neg]
  have hD (f : Test) (x : ℝ) : (dTest (dTest f)).val x = deriv (deriv f.val) x := by
    change (SchwartzMap.derivCLM ℂ (SchwartzMap.derivCLM ℂ f.val)) x = _
    rw [SchwartzMap.derivCLM_apply]
    congr 1
  have h₁ : Integrable (fun x => conj (deriv (deriv f.val) x) * g.val x) :=
    by simpa only [hD] using integrable_product (dTest (dTest f)) g
  have h₂ : Integrable (fun x => conj (f.val x) * deriv (deriv g.val) x) :=
    by simpa only [hD] using integrable_product f (dTest (dTest g))
  have h₃ : Integrable (fun x => (V x : ℂ) * conj (f.val x) * g.val x) := by
    have h := integrable_product (potentialTest V hV f) g
    change Integrable (fun x => conj ((V x : ℂ) * f.val x) * g.val x) at h
    simpa only [map_mul, Complex.conj_ofReal] using h
  have h₄ : Integrable (fun x => conj (f.val x) * ((V x : ℂ) * g.val x)) :=
    integrable_product f (potentialTest V hV g)
  have h₁' : Integrable (fun x => -(conj (deriv (deriv f.val) x) * g.val x)) := h₁.neg
  have h₂' : Integrable (fun x => -(conj (f.val x) * deriv (deriv g.val) x)) := h₂.neg
  rw [integral_add h₁' h₃, integral_add h₂' h₄, integral_neg, integral_neg]
  congr 1
  · have hp := deriv_product_integral (dTest f) g
    have hq := deriv_product_integral f (dTest g)
    have hd (z : Test) : ((dTest z).val : ℝ → ℂ) = deriv z.val :=
      funext (SchwartzMap.derivCLM_apply ℂ z.val)
    rw [hd f] at hp
    rw [hd g] at hq
    linear_combination hq - hp
  · apply integral_congr_ae
    filter_upwards [] with x
    ring

/-- The minimal expression before closure, as an actual partial linear map. -/
def preminimal (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) : HalfL2 →ₗ.[ℂ] HalfL2 where
  domain := LinearMap.range toHalf
  toFun := toHalf.comp ((testAction V hV).comp (LinearEquiv.ofInjective toHalf toHalf_injective).symm.toLinearMap)

theorem preminimal_symmetric (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    (preminimal V hV).IsFormalAdjoint (preminimal V hV) := by
  intro x y
  obtain ⟨f, hf⟩ := x.property
  obtain ⟨g, hg⟩ := y.property
  have hx : (LinearEquiv.ofInjective toHalf toHalf_injective) f = x := Subtype.ext hf
  have hy : (LinearEquiv.ofInjective toHalf toHalf_injective) g = y := Subtype.ext hg
  subst x
  subst y
  change inner ℂ (toHalf (testAction V hV ((LinearEquiv.ofInjective toHalf toHalf_injective).symm
    ((LinearEquiv.ofInjective toHalf toHalf_injective) f)))) (toHalf g) =
    inner ℂ (toHalf f) (toHalf (testAction V hV ((LinearEquiv.ofInjective toHalf toHalf_injective).symm
    ((LinearEquiv.ofInjective toHalf toHalf_injective) g))))
  simpa only [LinearEquiv.symm_apply_apply] using testAction_symmetric V hV f g

private def ofRealTest (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ioi 0) : Test := by
  have hc : HasCompactSupport (fun x => (g x : ℂ)) := hgc.mono' (by
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h]))
  refine ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg), ?_⟩
  refine ⟨tsupport g, hgc, hgs, fun x hx => ?_⟩
  change (g x : ℂ) = 0
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- Density in the actual half-line measure, detected by smooth real tests. -/
theorem testRange_dense : Dense ((LinearMap.range toHalf : Submodule ℂ HalfL2) : Set HalfL2) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro u hu
  have huL : LocallyIntegrableOn (u : ℝ → ℂ) (Ioi 0) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp u).locallyIntegrable (by norm_num))
  have ha := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero huL ?_
  · have hz : (u : ℝ → ℂ) =ᵐ[halfMeasure] (0 : ℝ → ℂ) := (ae_restrict_iff' measurableSet_Ioi).2 ha
    rw [Submodule.mem_bot]
    exact Lp.ext (hz.trans (Lp.coeFn_zero ℂ 2 halfMeasure).symm)
  · intro g hg hgc hgs
    let f := ofRealTest g hg hgc hgs
    have h : inner ℂ (toHalf f) u = 0 :=
      (Submodule.mem_orthogonal _ _).mp hu _ ⟨f, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h
    have he : (∫ x, inner ℂ (toHalf f x) (u x) ∂halfMeasure) =
        ∫ x, g x • u x := by
      calc
        _ = ∫ x, g x • u x ∂halfMeasure := by
          apply integral_congr_ae
          filter_upwards [toHalf_ae f] with x hx
          rw [hx, RCLike.inner_apply]
          change u x * conj (g x : ℂ) = g x • u x
          simp [Complex.real_smul, mul_comm]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hgx := image_eq_zero_of_notMem_tsupport (fun hc => hx (hgs hc))
          rw [hgx, zero_smul])
    rwa [← he]

theorem preminimal_dense (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    Dense ((preminimal V hV).domain : Set HalfL2) := testRange_dense

/-- The adjoint is the Hilbert-space adjoint, with no choice of boundary condition. -/
def adjointOperator (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) : HalfL2 →ₗ.[ℂ] HalfL2 :=
  (preminimal V hV).adjoint

theorem preminimal_le_adjoint (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    preminimal V hV ≤ adjointOperator V hV :=
  (preminimal_symmetric V hV).le_adjoint (preminimal_dense V hV)

theorem preminimal_closable (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    (preminimal V hV).IsClosable :=
  (LinearPMap.adjoint_isClosed (preminimal_dense V hV)).isClosable.leIsClosable
    (preminimal_le_adjoint V hV)

/-- The graph closure of the compactly supported test operator. -/
def minimalOperator (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) : HalfL2 →ₗ.[ℂ] HalfL2 :=
  (preminimal V hV).closure

theorem minimalOperator_closed (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) :
    (minimalOperator V hV).IsClosed := (preminimal_closable V hV).closure_isClosed

theorem sector_potential_smooth (R ℓ : ℝ) :
    ContDiffOn ℝ ∞ (schrodingerPotential R (ℓ*(ℓ+1)-2)) (Ioi 0) :=
  (contDiffOn_const.div (contDiff_id.pow 2).contDiffOn
    (fun _ hx => pow_ne_zero _ (mem_Ioi.mp hx).ne')).sub
    (contDiffOn_const.mul (contDiff_id.pow 2).contDiffOn)

private def testDomainPoint (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (φ : Test) :
    (preminimal V hV).domain :=
  (LinearEquiv.ofInjective toHalf toHalf_injective) φ

private theorem preminimal_on_test (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (φ : Test) :
    preminimal V hV (testDomainPoint V hV φ) = toHalf (testAction V hV φ) := by
  change toHalf (testAction V hV ((LinearEquiv.ofInjective toHalf toHalf_injective).symm
    ((LinearEquiv.ofInjective toHalf toHalf_injective) φ))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Distributional test condition for the adjoint graph. Interpreting this
weak equation as classical regularity is a separate step. -/
def WeakAction (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (u w : HalfL2) : Prop :=
  ∀ φ : Test, inner ℂ w (toHalf φ) = inner ℂ u (toHalf (testAction V hV φ))

theorem adjoint_graph_iff_weak (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V (Ioi 0)) (u w : HalfL2) :
    (u, w) ∈ (adjointOperator V hV).graph ↔ WeakAction V hV u w := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx, hw⟩ φ
    have h := (LinearPMap.adjoint_isFormalAdjoint (preminimal_dense V hV)) x
      (testDomainPoint V hV φ)
    change inner ℂ (adjointOperator V hV x) (toHalf φ) =
      inner ℂ x.val (preminimal V hV (testDomainPoint V hV φ)) at h
    rwa [hw, hx, preminimal_on_test] at h
  · intro h
    have h' (x : (preminimal V hV).domain) : inner ℂ w x.val =
        inner ℂ u (preminimal V hV x) := by
      let φ := (LinearEquiv.ofInjective toHalf toHalf_injective).symm x
      have hx : testDomainPoint V hV φ = x :=
        (LinearEquiv.ofInjective toHalf toHalf_injective).apply_symm_apply _
      rw [← hx, preminimal_on_test]
      exact h φ
    have hm : u ∈ (adjointOperator V hV).domain :=
      LinearPMap.mem_adjoint_domain_of_exists _ ⟨w, h'⟩
    exact ⟨⟨u,hm⟩, rfl, LinearPMap.adjoint_apply_eq (preminimal_dense V hV) _ h'⟩

/-- The paper's Liouville normal expression is −1/(8R) times this
Schrödinger expression, not the latter with the same sign. -/
theorem sector_normal_eq_testAction (R ℓ : ℝ) (f : Test) (x : ℝ) :
    normal R (ℓ*(ℓ+1)-2) f.val x =
      (-(1 / (8 * (R : ℂ)))) *
        (testAction (schrodingerPotential R (ℓ*(ℓ+1)-2)) (sector_potential_smooth R ℓ) f).val x := by
  rw [testAction_apply]
  unfold normal schrodingerPotential
  push_cast
  ring

#print axioms preminimal_symmetric
#print axioms preminimal_dense
#print axioms preminimal_closable
#print axioms minimalOperator_closed
#print axioms adjoint_graph_iff_weak
#print axioms sector_normal_eq_testAction

end Graviton.Radial.Operator
