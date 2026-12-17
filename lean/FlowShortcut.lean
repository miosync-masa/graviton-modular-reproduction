import FlowCore
import FlowClosure

/-! Wiring the invariant-flow deficiency theorem to the graph-closure
argument. The geometric pairing and the physical cutoff sequence are
explicit inputs; neither is assumed inside the operator lemmas. -/

noncomputable section
open Set Filter LinearPMap Complex
open scoped Topology ComplexConjugate

namespace Graviton.FlowShortcut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The shifted restriction as a linear map with its original domain. -/
def shiftMap (S : H →ₗ.[ℂ] H) (σ : ℝ) : S.domain →ₗ[ℂ] H :=
  S.toFun - ((σ : ℂ) * I) • S.domain.subtype

/-- The supplied invariant-flow result makes either shifted range dense.
The proof takes the orthogonal complement in the given Hilbert space. -/
theorem dense_shift_range (S : H →ₗ.[ℂ] H) (hD : Dense (S.domain : Set H))
    (U : ℝ → S.domain → S.domain) (hU0 : ∀ v, U 0 v = v)
    (hUn : ∀ s v, ‖(U s v : H)‖ ≤ ‖(v : H)‖)
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S (U s v)) s)
    {σ : ℝ} (hσ : σ ≠ 0) :
    Dense (Set.range (shiftMap S σ)) := by
  change Dense ((LinearMap.range (shiftMap S σ) : Submodule ℂ H) : Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro w hw
  rw [Submodule.mem_bot]
  exact Graviton.FlowCore.deficiency_zero S.domain hD S.toFun U hU0 hUn hU hσ w (fun v => by
    have hz := (Submodule.mem_orthogonal' (LinearMap.range (shiftMap S σ)) w).mp hw
      (shiftMap S σ v) ⟨v, rfl⟩
    change inner ℂ w (S v - ((σ : ℂ) * I) • (v : H)) = 0 at hz
    simpa only [inner_sub_right, inner_smul_right, sub_eq_zero] using hz)

/-- The restriction to a dense invariant flow core has the same closure
as the supplied self-adjoint generator. One shifted range suffices. -/
theorem flow_core_closure (S B : H →ₗ.[ℂ] H) (hB : IsSelfAdjoint B) (hle : S ≤ B)
    (hD : Dense (S.domain : Set H))
    (U : ℝ → S.domain → S.domain) (hU0 : ∀ v, U 0 v = v)
    (hUn : ∀ s v, ‖(U s v : H)‖ ≤ ‖(v : H)‖)
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S (U s v)) s) :
    S.closure = B := by
  apply Graviton.FlowClosure.closure_eq_of_dense_shift_range hle hB
  have h := dense_shift_range S hD U hU0 hUn hU (show (1 : ℝ) ≠ 0 by norm_num)
  simpa only [shiftMap, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.subtype_apply,
    Complex.ofReal_one, one_mul] using h

/-- Graph-core form of the shortcut. Here S is k₁ restricted to the local
flow core and A is k_R on its Fourier test core. The pairing first gives
A ≤ B, so closedness of B identifies the cutoff image limit. The cutoff
hypothesis therefore asks only for convergence of the images. -/
theorem shortcut_closure
    {A S B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hle : S ≤ B)
    (hD : Dense (S.domain : Set H))
    (U : ℝ → S.domain → S.domain) (hU0 : ∀ v, U 0 v = v)
    (hUn : ∀ s v, ‖(U s v : H)‖ ≤ ‖(v : H)‖)
    (hU : ∀ v s, HasDerivAt (fun t : ℝ => (U t v : H)) (I • S (U s v)) s)
    (hpair : S.IsFormalAdjoint A)
    (hcut : ∀ x : S.domain, ∃ (v : ℕ → A.domain) (y : H),
      Tendsto (fun n => (v n : H)) atTop (𝓝 (x : H)) ∧ Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    A.closure = B := by
  have hS := flow_core_closure S B hB hle hD U hU0 hUn hU
  have hSc := hB.isClosed.isClosable.leIsClosable hle
  have hAB := Graviton.FlowClosure.le_generator_of_core_pairing hB hSc hS hpair
  have hAc := hB.isClosed.isClosable.leIsClosable hAB
  have hBc : B.closure = B :=
    le_antisymm (le_of_le_graph (by
      rw [← hB.isClosed.isClosable.graph_closure_eq_closure_graph, hB.isClosed.submodule_topologicalClosure_eq]))
      B.le_closure
  have hSA : S ≤ A.closure := by
    apply le_of_le_graph
    intro p hp
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' S).1 hp
    obtain ⟨v,y,hv,hAv⟩ := hcut x
    have hclosed : IsClosed (B.graph : Set (H × H)) := hB.isClosed
    have hh : ((x : H),y) ∈ (B.graph : Set (H × H)) :=
      hclosed.mem_of_tendsto (hv.prodMk_nhds hAv)
        (Eventually.of_forall fun n => le_graph_of_le hAB
          ((LinearPMap.mem_graph_iff A).2 ⟨v n, rfl, rfl⟩))
    obtain ⟨x', hx', hy⟩ := (LinearPMap.mem_graph_iff B).1 hh
    have hy' : S x = y := (hle.2 hx'.symm).trans hy
    rw [hy']
    exact Graviton.FlowClosure.graph_in_closure_of_approx hAc v hv hAv
  apply le_antisymm
  · simpa only [hBc] using hB.isClosed.isClosable.closure_mono hAB
  · have hAA : A.closure.closure = A.closure :=
      le_antisymm (le_of_le_graph (by
        rw [← hAc.closureIsClosable.graph_closure_eq_closure_graph,
          hAc.closure_isClosed.submodule_topologicalClosure_eq])) A.closure.le_closure
    simpa only [hS, hAA] using hAc.closureIsClosable.closure_mono hSA

#print axioms dense_shift_range
#print axioms flow_core_closure
#print axioms shortcut_closure
end Graviton.FlowShortcut
