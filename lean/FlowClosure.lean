import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Operator-theoretic closure lemmas for the invariant-flow route.
The graph-limit input is explicit: convergence of the approximating images
must be to the action of the given generator, not merely to some limit. -/

noncomputable section

open Set Filter LinearPMap
open scoped Topology ComplexConjugate

namespace Graviton.FlowClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The approximating graph vectors locate the limiting graph point exactly. -/
theorem graph_in_closure_of_approx
    {A : H →ₗ.[ℂ] H} (hc : A.IsClosable) {x y : H}
    (v : ℕ → A.domain)
    (hv : Tendsto (fun n => ((v n : A.domain) : H)) atTop (𝓝 x))
    (hAv : Tendsto (fun n => A (v n)) atTop (𝓝 y)) :
    (x,y) ∈ A.closure.graph := by
  rw [← hc.graph_closure_eq_closure_graph]
  exact mem_closure_of_tendsto (hv.prodMk_nhds hAv)
    (Eventually.of_forall fun n => (LinearPMap.mem_graph_iff A).2 ⟨v n, rfl, rfl⟩)

/-- A densely defined symmetric operator with the graph-core restriction of
a self-adjoint generator in its closure necessarily closes to the generator. -/
theorem closure_eq_generator
    {A S B : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hs : A.IsFormalAdjoint A)
    (hB : IsSelfAdjoint B) (hS : S.closure = B)
    (hgraph : S ≤ A.closure) : A.closure = B := by
  have ha : A ≤ A.adjoint := hs.le_adjoint hd
  have hadj : A.adjoint.IsClosed := adjoint_isClosed hd
  have hAc : A.IsClosable := hadj.isClosable.leIsClosable ha
  have hAB : B ≤ A.closure := by
    have he : A.closure.closure = A.closure :=
      le_antisymm (le_of_le_graph (by
        rw [← hAc.closureIsClosable.graph_closure_eq_closure_graph,
          hAc.closure_isClosed.submodule_topologicalClosure_eq])) A.closure.le_closure
    simpa only [hS, he] using hAc.closureIsClosable.closure_mono hgraph
  have hAa : A.closure ≤ A.adjoint := by
    have h := hadj.isClosable.closure_mono ha
    have he : A.adjoint.closure = A.adjoint :=
      le_antisymm (le_of_le_graph (by
        rw [← hadj.isClosable.graph_closure_eq_closure_graph, hadj.submodule_topologicalClosure_eq]))
      A.adjoint.le_closure
    rwa [he] at h
  have hBa : B ≤ A.adjoint := hAB.trans hAa
  have hform : B.IsFormalAdjoint A := by
    intro x y
    let x' : A.adjoint.domain := ⟨x.val, hBa.1 x.property⟩
    have he : B x = A.adjoint x' := hBa.2 rfl
    have hh := adjoint_isFormalAdjoint hd x' y
    rwa [← he] at hh
  have hAB' : A ≤ B := by
    have h := hform.le_adjoint hB.dense_domain
    rwa [isSelfAdjoint_def.mp hB] at h
  have hBcl : B.closure = B :=
    le_antisymm (le_of_le_graph (by
      rw [← hB.isClosed.isClosable.graph_closure_eq_closure_graph, hB.isClosed.submodule_topologicalClosure_eq]))
      B.le_closure
  exact le_antisymm (by simpa only [hBcl] using hB.isClosed.isClosable.closure_mono hAB') hAB

/-- A pairing identity against any graph core for a self-adjoint
generator already puts the test operator inside that generator. -/
theorem le_generator_of_core_pairing {A S B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hSc : S.IsClosable) (hS : S.closure = B)
    (hp : S.IsFormalAdjoint A) : A ≤ B := by
  have hform : B.IsFormalAdjoint A := by
    intro x y
    let Z : Set (H × H) := {p | inner ℂ p.2 (y : H) = inner ℂ p.1 (A y)}
    have hZ : IsClosed Z := isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (S.graph : Set (H × H)) ⊆ Z := by
      intro p h
      obtain ⟨z, rfl⟩ := (LinearPMap.mem_graph_iff' S).1 h
      exact hp z y
    have hx : ((x : H), B x) ∈ (B.graph : Set (H × H)) :=
      (LinearPMap.mem_graph_iff B).2 ⟨x, rfl, rfl⟩
    have he : closure (S.graph : Set (H × H)) = (B.graph : Set (H × H)) :=
      congrArg (fun G : Submodule ℂ (H × H) => (G : Set (H × H)))
        (hSc.graph_closure_eq_closure_graph.trans (congrArg LinearPMap.graph hS))
    exact (closure_minimal hsub hZ) (he.symm ▸ hx)
  simpa only [isSelfAdjoint_def.mp hB] using hform.le_adjoint hB.dense_domain

omit [CompleteSpace H] in
private theorem shifted_norm_sq {B : H →ₗ.[ℂ] H} (hs : B.IsFormalAdjoint B)
    (x : B.domain) :
    ‖B x - Complex.I • (x : H)‖^2 = ‖B x‖^2 + ‖(x : H)‖^2 := by
  have h := hs x x
  have hc := inner_conj_symm (𝕜 := ℂ) (x : H) (B x)
  rw [← h] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  have hz : (inner ℂ (B x) (x : H)).im = 0 := by linarith
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul, inner_smul_right]
  change _ - 2 * (Complex.I * inner ℂ (B x) (x : H)).re + _ = _
  simp [Complex.mul_re, hz]

/-- Density of one shifted range already gives a graph core for a known
self-adjoint extension. No extra assertion about deficiency indices is needed
to obtain this graph approximation. -/
theorem closure_eq_of_dense_shift_range
    {S B : H →ₗ.[ℂ] H} (hle : S ≤ B) (hB : IsSelfAdjoint B)
    (hd : Dense (range (fun x : S.domain => S x - Complex.I • (x : H)))) :
    S.closure = B := by
  have hBs : B.IsFormalAdjoint B := by
    have h := adjoint_isFormalAdjoint hB.dense_domain
    rwa [isSelfAdjoint_def.mp hB] at h
  have hSc := hB.isClosed.isClosable.leIsClosable hle
  apply le_antisymm
  · have he : B.closure = B :=
      le_antisymm (le_of_le_graph (by
        rw [← hB.isClosed.isClosable.graph_closure_eq_closure_graph, hB.isClosed.submodule_topologicalClosure_eq]))
        B.le_closure
    simpa only [he] using hB.isClosed.isClosable.closure_mono hle
  · apply le_of_le_graph
    intro p hp
    obtain ⟨x, rfl⟩ := (LinearPMap.mem_graph_iff' B).mp hp
    let shifted := fun u : S.domain => S u - Complex.I • (u : H)
    obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp (hd (B x - Complex.I • (x : H)))
    have hae (n : ℕ) : ∃ u : S.domain, shifted u = a n := ha n
    choose u hu using hae
    let v : ℕ → B.domain := fun n => ⟨(u n : H), hle.1 (u n).property⟩
    have hv (n : ℕ) : B (v n) = S (u n) := (hle.2 rfl).symm
    have hz : Tendsto (fun n => a n - (B x - Complex.I • (x : H))) atTop (𝓝 0) := by
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := B x - Complex.I • (x : H)))
    have hb (n : ℕ) :
        ‖a n - (B x - Complex.I • (x : H))‖^2 =
          ‖S (u n) - B x‖^2 + ‖((u n : S.domain) : H) - (x : H)‖^2 := by
      rw [← hu n]
      have h := shifted_norm_sq hBs (v n - x)
      rw [LinearPMap.map_sub, hv] at h
      change ‖S (u n) - B x - Complex.I • ((u n : H) - (x : H))‖^2 = _ at h
      simpa only [shifted, smul_sub, sub_sub_sub_comm] using h
    have hx₁ : Tendsto (fun n => ((u n : S.domain) : H) - (x : H)) atTop (𝓝 0) :=
      squeeze_zero_norm (f := fun n => (u n : H) - (x : H))
        (a := fun n => ‖a n - (B x - Complex.I • (x : H))‖) (fun n => by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [hb n]
        exact le_add_of_nonneg_left (sq_nonneg _)) (by simpa only [norm_zero] using hz.norm)
    have hx₂ : Tendsto (fun n => S (u n) - B x) atTop (𝓝 0) :=
      squeeze_zero_norm (f := fun n => S (u n) - B x)
        (a := fun n => ‖a n - (B x - Complex.I • (x : H))‖) (fun n => by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [hb n]
        exact le_add_of_nonneg_right (sq_nonneg _)) (by simpa only [norm_zero] using hz.norm)
    exact graph_in_closure_of_approx hSc u
      (by simpa only [zero_add, sub_add_cancel] using hx₁.add (tendsto_const_nhds (x := (x : H))))
      (by simpa only [zero_add, sub_add_cancel] using hx₂.add (tendsto_const_nhds (x := B x)))

#print axioms graph_in_closure_of_approx
#print axioms closure_eq_generator
#print axioms le_generator_of_core_pairing
#print axioms closure_eq_of_dense_shift_range
end Graviton.FlowClosure
