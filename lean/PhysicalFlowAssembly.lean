import LocalFlowGraph
import AnnularPhysicalOperator
import PhysicalLocalPairing
import FiniteTestStrong

/-! Assemble the actual annular operator and local test generator in the
same physical Hilbert space. Covariance and density are representation
inputs; no separate generator, annular graph approximation, or adjoint
domain is assumed. -/
noncomputable section
open Set Filter Complex Graviton.Axis
open scoped Topology ContDiff
open Graviton.CurvaturePairing Graviton.ConformalVariation Graviton.CurvatureEnergy Graviton.CurvatureIntegral
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

local instance (priority := 2000) ambientInner : InnerProductSpace ℂ FourierTensorL2 := inferInstance
local instance (priority := 2000) physicalInner : InnerProductSpace ℂ PhysicalFourierSpace :=
  physicalFourierSubmodule.innerProductSpace
local instance (priority := 2000) physicalRealNormed : NormedSpace ℝ PhysicalFourierSpace := inferInstance

private abbrev physicalSelfAdjoint (A : PhysicalFourierSpace →ₗ.[ℂ] PhysicalFourierSpace) : Prop :=
  @IsSelfAdjoint _ (@LinearPMap.instStar ℂ PhysicalFourierSpace
    inferInstance inferInstance inferInstance inferInstance) A

abbrev RealLocalizedTest (R : ℝ) := {φ : LocalTestPair (chartDiamond R) // φ.IsReal}

def localTestVector {R : ℝ} (φ : LocalTestPair (chartDiamond R)) : PhysicalFourierSpace :=
  physicalSmearing φ.e φ.b φ.symE φ.symB

def realSmear (R : ℝ) (φ : RealLocalizedTest R) : PhysicalFourierSpace := localTestVector (R := R) φ.1

def derivativeSmear {R : ℝ} (hR : 0 < R) (φ : RealLocalizedTest R) : PhysicalFourierSpace :=
  localTestVector (R := R) (finiteLocalizedTestFirst hR φ.1)

def finiteRealTest {R : ℝ} (hR : 0 < R) (s : ℝ) (φ : RealLocalizedTest R) :
    RealLocalizedTest R :=
  ⟨finiteLocalizedTest hR φ.1 s, finiteLocalizedTest_real hR φ.1 s⟩

structure LocalDiamondFlow (R : ℝ) (hR : 0 < R) where
  U : ℝ → PhysicalFourierSpace →ₗ[ℂ] PhysicalFourierSpace
  zero : ∀ x : PhysicalFourierSpace, U 0 x = x
  add : ∀ (s t : ℝ) (x : PhysicalFourierSpace), U (s+t) x = U s (U t x)
  conservesInner : ∀ (s : ℝ) (x y : PhysicalFourierSpace), @inner ℂ PhysicalFourierSpace _ (U s x) (U s y) = @inner ℂ PhysicalFourierSpace _ x y
  cov : ∀ (s : ℝ) (φ : RealLocalizedTest R), realSmear R (finiteRealTest hR s φ) = U s (realSmear R φ)
  dense : Dense ((Submodule.span ℂ (Set.range (realSmear R)) :
    Submodule ℂ PhysicalFourierSpace) : Set PhysicalFourierSpace)

def localSmearGenerator {R : ℝ} (hR : 0 < R) :
    PhysicalFourierSpace →ₗ.[ℂ] PhysicalFourierSpace :=
  Graviton.LocalFlowGraph.generator (H := PhysicalFourierSpace) (realSmear R) (derivativeSmear hR)

theorem LocalDiamondFlow.deriv {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR)
    (φ : RealLocalizedTest R) :
    HasDerivAt (fun s => F.U s (realSmear R φ)) (derivativeSmear hR φ) 0 := by
  have h : HasDerivAt (fun s => realSmear R (finiteRealTest hR s φ))
      (derivativeSmear hR φ) 0 := finiteLocalizedTest_smearing_hasDerivAt_zero hR φ.1
  have he : (fun s => realSmear R (finiteRealTest hR s φ)) =
      (fun s => F.U s (realSmear R φ)) := funext fun s => F.cov s φ
  rwa [he] at h

theorem LocalDiamondFlow.invariant {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR)
    (s : ℝ) (φ : RealLocalizedTest R) : F.U s (realSmear R φ) ∈ Set.range (realSmear R) :=
  ⟨finiteRealTest hR s φ, F.cov s φ⟩

theorem LocalDiamondFlow.localClosure_selfAdjoint {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR) :
    physicalSelfAdjoint (localSmearGenerator hR).closure := by
  exact Graviton.LocalFlowGraph.generator_selfAdjoint (H := PhysicalFourierSpace)
    (X := RealLocalizedTest R) (realSmear R) (derivativeSmear hR) F.U
    F.deriv F.invariant F.add F.zero F.conservesInner F.dense

theorem LocalDiamondFlow.derivative_null {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR)
    (φ : RealLocalizedTest R) (hφ : realSmear R φ = 0) : derivativeSmear hR φ = 0 := by
  have h := F.deriv φ
  simp only [hφ,map_zero] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (0 : PhysicalFourierSpace))

private theorem annularGraph_smear_approx {R : ℝ} (hR : 0 < R) (φ : RealLocalizedTest R) :
    ∃ y, (realSmear R φ, y) ∈ (annularOperator R (ne_of_gt hR)).graph.topologicalClosure := by
  let A := annularOperator R (ne_of_gt hR)
  obtain ⟨T,hTT,y,hlim⟩ := physicalSmearing_graph_approx R (ne_of_gt hR) φ.1.e φ.1.b φ.1.symE φ.1.symB
  refine ⟨y,A.graph.isClosed_topologicalClosure.mem_of_tendsto hlim ?_⟩
  exact Eventually.of_forall fun n =>
    Submodule.le_topologicalClosure _ (annularOperator_mem_graph R (ne_of_gt hR) (T n) (hTT n))

theorem LocalDiamondFlow.annular_closure_of_pairing {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR)
    (hpair : ∀ φ : RealLocalizedTest R, ∀ u : (annularOperator R (ne_of_gt hR)).domain,
      (@inner ℂ PhysicalFourierSpace _ (derivativeSmear hR φ) (u : PhysicalFourierSpace)).re =
        (@inner ℂ PhysicalFourierSpace _ (realSmear R φ) ((-I) • annularOperator R (ne_of_gt hR) u)).re) :
    (annularOperator R (ne_of_gt hR)).closure = (localSmearGenerator hR).closure ∧
      physicalSelfAdjoint (annularOperator R (ne_of_gt hR)).closure := by
  have hd : Dense ((localSmearGenerator hR).domain : Set PhysicalFourierSpace) :=
    (Graviton.LocalFlowGraph.generator_domain (H := PhysicalFourierSpace)
      (realSmear R) (derivativeSmear hR)).symm ▸ F.dense
  refine Graviton.FlowSelfAdjoint.shortcut_closure_without_generator (H := PhysicalFourierSpace)
    (A := annularOperator R (ne_of_gt hR)) (S := localSmearGenerator hR) hd
    (Graviton.LocalFlowGraph.restrictFlow (H := PhysicalFourierSpace)
      (realSmear R) (derivativeSmear hR) F.U F.invariant)
    (fun x => Subtype.ext (F.zero (x : PhysicalFourierSpace)))
    (fun s x y => F.conservesInner s x y)
    (Graviton.LocalFlowGraph.generator_deriv (H := PhysicalFourierSpace) (realSmear R) (derivativeSmear hR) F.U F.deriv F.invariant F.add)
    (Graviton.LocalFlowGraph.generator_formalAdjoint (H := PhysicalFourierSpace)
      (realSmear R) (derivativeSmear hR) F.U (annularOperator R (ne_of_gt hR)) F.deriv hpair)
    (Graviton.LocalFlowGraph.generator_cutoff (H := PhysicalFourierSpace)
      (realSmear R) (derivativeSmear hR) (annularOperator R (ne_of_gt hR)) (annularGraph_smear_approx hR))

/-- The real-test version of local comparison: covariance differentiates
the null tests, and Cauchy uniqueness gives the annular pairing.
The derivative transpose in the chart remains explicit here. -/
theorem LocalDiamondFlow.physical_pairing_of_variation {R : ℝ} {hR : 0 < R}
    (F : LocalDiamondFlow R hR)
    (G : ∀ u : CoreTensor, TT (pack u).val → PhysicalVariation R (ne_of_gt hR) u)
    (hDual : ∀ (φ : RealLocalizedTest R) u hu,
      chartSmear φ.1.e φ.1.b (realChart (G u hu).VE) (realChart (G u hu).VB) =
        chartSmear (finiteLocalizedTestFirst hR φ.1).e (finiteLocalizedTestFirst hR φ.1).b
          (realChart (freeElectricReal u)) (realChart (freeMagneticReal u)))
    (φ : RealLocalizedTest R) (a : (annularOperator R (ne_of_gt hR)).domain) :
    (@inner ℂ PhysicalFourierSpace _ (derivativeSmear hR φ) (a : PhysicalFourierSpace)).re =
      (@inner ℂ PhysicalFourierSpace _ (realSmear R φ) ((-I) • annularOperator R (ne_of_gt hR) a)).re := by
  obtain ⟨u,hu,ha,hka⟩ := annularOperator_graph_rep R (ne_of_gt hR) a
  let C := (G u hu).toComparison hu
  have hV (w : SpacetimeFrequency) (i j : Axis) : realChart C.VE w i j = realChart C.VE w j i :=
    congrArg Complex.ofReal (C.symVE _ _ i j)
  have hB (w : SpacetimeFrequency) (i j : Axis) : realChart C.VB w i j = realChart C.VB w j i :=
    congrArg Complex.ofReal (C.symVB _ _ i j)
  have hWeak (ψ : LocalTestPair (chartDiamond R)) (hψ : ψ.IsReal) :
      (chartSmear ψ.e ψ.b (chartResidualE (realChart C.VE) (realChart C.VB))
        (chartResidualB (realChart C.VE) (realChart C.VB))).re = 0 := by
    rw [freeTranspose_chartSmear ψ.e ψ.b ψ.compactE ψ.compactB ψ.symE ψ.symB
      _ _ (realChart_C1 C.cVE) (realChart_C1 C.cVB) hV hB]
    let η : RealLocalizedTest R := ⟨ψ.transpose,hψ.transpose⟩
    change (chartSmear η.1.e η.1.b (realChart (G u hu).VE) (realChart (G u hu).VB)).re = 0
    rw [hDual η u hu]
    have hreal := finiteLocalizedTestFirst_real hR η.1
    rw [physicalSmearing_real_pairing (finiteLocalizedTestFirst hR η.1) hreal.1 hreal.2 u hu]
    change (@inner ℂ PhysicalFourierSpace _ (derivativeSmear hR η) (physicalCoreVector u hu)).re = 0
    have hn : realSmear R η = 0 := by
      apply physicalFourierEmbed.injective
      change ψ.transpose.vector = 0
      exact LocalTestPair.transpose_vector_zero ψ
    rw [F.derivative_null η hn, inner_zero_left, zero_re]
  have hCompare (q : Event) (hq : q ∈ diamond R) :
      C.VE q.1 q.2 = C.FE q.1 q.2 ∧ C.VB q.1 q.2 = C.FB q.1 q.2 :=
    c1_curvature_eq_in_diamond C.VE C.VB C.FE C.FB C.cVE C.cVB C.cFE C.cFB
      (fun s p hp => ⟨system_of_chart_weak C.cVE C.cVB C.symVE C.symVB hWeak (q := (s,p)) hp,
        C.freeSystem (s,p) hp⟩) C.slice hq
  have hsm := chartSmear_eq_of_local φ.1
    (E := realChart C.VE) (B := realChart C.VB) (E' := realChart C.FE) (B' := realChart C.FB)
    (fun w hw => by
      obtain ⟨he,hb⟩ := hCompare (eventCoords w) hw
      exact ⟨funext fun i => funext fun j => congrArg Complex.ofReal (congrFun (congrFun he i) j),
        funext fun i => funext fun j => congrArg Complex.ofReal (congrFun (congrFun hb i) j)⟩)
  rw [ha,hka]
  have hd := finiteLocalizedTestFirst_real hR φ.1
  rw [show (@inner ℂ PhysicalFourierSpace _ (derivativeSmear hR φ) (physicalCoreVector u hu)).re = _ from
    (physicalSmearing_real_pairing (finiteLocalizedTestFirst hR φ.1) hd.1 hd.2 u hu).symm, ← hDual φ u hu]
  exact (congrArg Complex.re hsm).trans
    (localTest_velocity_pairing φ.1 φ.2.1 φ.2.2 R (ne_of_gt hR) u hu)

theorem LocalDiamondFlow.annular_closure_of_variation {R : ℝ} {hR : 0 < R}
    (F : LocalDiamondFlow R hR)
    (G : ∀ u : CoreTensor, TT (pack u).val → PhysicalVariation R (ne_of_gt hR) u)
    (hDual : ∀ (φ : RealLocalizedTest R) u hu,
      chartSmear φ.1.e φ.1.b (realChart (G u hu).VE) (realChart (G u hu).VB) =
        chartSmear (finiteLocalizedTestFirst hR φ.1).e (finiteLocalizedTestFirst hR φ.1).b
          (realChart (freeElectricReal u)) (realChart (freeMagneticReal u))) :
    (annularOperator R (ne_of_gt hR)).closure = (localSmearGenerator hR).closure ∧
      physicalSelfAdjoint (annularOperator R (ne_of_gt hR)).closure :=
  F.annular_closure_of_pairing (F.physical_pairing_of_variation G hDual)

#print axioms LocalDiamondFlow.annular_closure_of_variation

end Graviton.SchwartzFourier
