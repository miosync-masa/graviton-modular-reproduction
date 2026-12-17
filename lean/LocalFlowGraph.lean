import FlowSelfAdjoint
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Construct a local generator, rather than assuming one exists on the space of
smears. Differentiation of a zero linear combination establishes descent. -/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace Graviton.LocalFlowGraph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X : Type*} (v d : X → H) (U : ℝ → H →ₗ[ℂ] H)

def orbitGraph : Submodule ℂ (H × H) :=
  Submodule.span ℂ (Set.range fun x => (v x, (-I) • d x))

theorem orbitGraph_deriv
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    {p : H × H} (hp : p ∈ orbitGraph v d) :
    HasDerivAt (fun s => U s p.1) (I • p.2) 0 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x, rfl⟩ := hp
    simpa only [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] using hder x
  | zero => simpa only [Prod.fst_zero, Prod.snd_zero, map_zero, smul_zero] using
      (hasDerivAt_const (0 : ℝ) (0 : H))
  | add p q _ _ hp hq =>
    simpa only [Prod.fst_add, Prod.snd_add, map_add, smul_add, Pi.add_apply] using hp.add hq
  | smul c p _ hp =>
    simpa only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_comm I c, Pi.smul_apply] using hp.const_smul c

theorem orbitGraph_vertical_zero
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    (p : H × H) (hp : p ∈ orbitGraph v d) (h0 : p.1 = 0) : p.2 = 0 := by
  have h := orbitGraph_deriv v d U hder hp
  simp only [h0, map_zero] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) (0 : H))
  exact (smul_eq_zero.mp hz).resolve_left I_ne_zero

def generator : H →ₗ.[ℂ] H := (orbitGraph v d).toLinearPMap

theorem generator_domain :
    (generator v d).domain = Submodule.span ℂ (Set.range v) := by
  rw [generator, Submodule.toLinearPMap_domain, orbitGraph, Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩

def generatorVector (x : X) : (generator v d).domain :=
  ⟨v x, generator_domain v d ▸ Submodule.subset_span (Set.mem_range_self x)⟩

theorem generator_action
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0) (x : X) :
    generator v d (generatorVector v d x) = (-I) • d x := by
  have h : (v x, (-I) • d x) ∈ (generator v d).graph := by
    rw [generator, Submodule.toLinearPMap_graph_eq _ (orbitGraph_vertical_zero v d U hder)]
    exact Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨y,hy,hz⟩ := (LinearPMap.mem_graph_iff _).1 h
  have he : y = generatorVector v d x := Subtype.ext hy
  exact he ▸ hz

theorem generator_deriv_zero (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    (x : (generator v d).domain) :
    HasDerivAt (fun s => U s (x : H)) (I • generator v d x) 0 := by
  have h := (generator v d).mem_graph x
  have he : (generator v d).graph = orbitGraph v d :=
    Submodule.toLinearPMap_graph_eq _ (orbitGraph_vertical_zero v d U hder)
  rw [he] at h
  exact orbitGraph_deriv v d U hder h

theorem generator_invariant (hT : ∀ s x, U s (v x) ∈ Set.range v)
    (s : ℝ) (x : (generator v d).domain) :
    U s (x : H) ∈ (generator v d).domain := by
  have hx : (x : H) ∈ Submodule.span ℂ (Set.range v) :=
    generator_domain v d ▸ x.2
  apply Eq.mpr (congrArg (fun D : Submodule ℂ H => U s (x : H) ∈ D) (generator_domain v d))
  refine Submodule.span_induction (p := fun y _ => U s y ∈ Submodule.span ℂ (Set.range v))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (hT s i)
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

def restrictFlow (hT : ∀ s x, U s (v x) ∈ Set.range v)
    (s : ℝ) (x : (generator v d).domain) : (generator v d).domain :=
  ⟨U s (x : H), generator_invariant v d U hT s x⟩

theorem generator_deriv
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    (hT : ∀ s x, U s (v x) ∈ Set.range v)
    (hadd : ∀ s t x, U (s+t) x = U s (U t x))
    (x : (generator v d).domain) (s : ℝ) :
    HasDerivAt (fun t => U t (x : H))
      (I • generator v d (restrictFlow v d U hT s x)) s := by
  have h := generator_deriv_zero v d U hder (restrictFlow v d U hT s x)
  have hh : HasDerivAt (fun t => U (t-s) (U s (x : H)))
      (I • generator v d (restrictFlow v d U hT s x)) s :=
    HasDerivAt.comp_sub_const s s (by simpa only [sub_self] using h)
  have he : (fun t => U (t-s) (U s (x : H))) = (fun t => U t (x : H)) := by
    funext t
    rw [← hadd, sub_add_cancel]
  rwa [he] at hh

theorem generator_selfAdjoint [CompleteSpace H]
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    (hT : ∀ s x, U s (v x) ∈ Set.range v)
    (hadd : ∀ s t x, U (s+t) x = U s (U t x))
    (h0 : ∀ x, U 0 x = x)
    (hi : ∀ s x y, inner ℂ (U s x) (U s y) = inner ℂ x y)
    (hD : Dense ((Submodule.span ℂ (Set.range v) : Submodule ℂ H) : Set H)) :
    IsSelfAdjoint (generator v d).closure :=
  Graviton.FlowSelfAdjoint.flow_closure_selfAdjoint (generator v d)
    (generator_domain v d ▸ hD) (restrictFlow v d U hT)
    (fun x => Subtype.ext (h0 (x : H))) (fun s x y => hi s (x : H) (y : H))
    (generator_deriv v d U hder hT hadd)

/-- Extend graph approximation from each generator to its entire complex span. -/
theorem generator_cutoff (A : H →ₗ.[ℂ] H)
    (hcover : ∀ φ : X, ∃ y, (v φ,y) ∈ A.graph.topologicalClosure)
    (x : (generator v d).domain) :
    ∃ (z : ℕ → A.domain) (y : H),
      Tendsto (fun n => (z n : H)) atTop (𝓝 (x : H)) ∧
        Tendsto (fun n => A (z n)) atTop (𝓝 y) := by
  let C := A.graph.topologicalClosure
  have hspan : (Submodule.span ℂ (Set.range v)) ≤ C.map (LinearMap.fst ℂ H H) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨φ,rfl⟩
      obtain ⟨y,hy⟩ := hcover φ
      exact ⟨(v φ,y),hy,rfl⟩)
  have hx : (x : H) ∈ Submodule.span ℂ (Set.range v) := generator_domain v d ▸ x.2
  obtain ⟨p,hp,he⟩ := hspan hx
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose z hz1 hz2 using fun n => (LinearPMap.mem_graph_iff A).1 (hf n)
  have hfst := continuous_fst.continuousAt.tendsto.comp hlim
  have hsnd := continuous_snd.continuousAt.tendsto.comp hlim
  have e1 : (fun n => (z n : H)) = Prod.fst ∘ f := funext hz1
  have e2 : (fun n => A (z n)) = Prod.snd ∘ f := funext hz2
  refine ⟨z,p.2,?_,?_⟩
  · rw [e1]
    exact (show p.1 = (x : H) from he) ▸ hfst
  · rw [e2]
    exact hsnd

theorem generator_formalAdjoint (A : H →ₗ.[ℂ] H)
    (hder : ∀ x, HasDerivAt (fun s => U s (v x)) (d x) 0)
    (hpair : ∀ x : X, ∀ u : A.domain, (inner ℂ (d x) (u : H)).re =
      (inner ℂ (v x) ((-I) • A u)).re) :
    (generator v d).IsFormalAdjoint A := by
  have hg (φ : X) (u : A.domain) :
      inner ℂ ((-I) • d φ) (u : H) = inner ℂ (v φ) (A u) := by
    have hi (u : A.domain) :
        (inner ℂ ((-I) • d φ) (u : H)).im = (inner ℂ (v φ) (A u)).im := by
      simpa [inner_smul_left, inner_smul_right, Complex.mul_re, Complex.mul_im] using hpair φ u
    apply Complex.ext
    · simpa [LinearPMap.map_smul, inner_smul_right, Complex.mul_im] using hi (I • u)
    · exact hi u
  intro x u
  have hx := (generator v d).mem_graph x
  have he : (generator v d).graph = orbitGraph v d :=
    Submodule.toLinearPMap_graph_eq _ (orbitGraph_vertical_zero v d U hder)
  rw [he] at hx
  suffices hh : ∀ p ∈ orbitGraph v d,
      inner ℂ p.2 (u : H) = inner ℂ p.1 (A u) from hh _ hx
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨φ,rfl⟩ := hp; exact hg φ u
  | zero => simp
  | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hp, hq]
  | smul c p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hp]

#print axioms generator_selfAdjoint

end Graviton.LocalFlowGraph
