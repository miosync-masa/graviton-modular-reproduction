import FiniteWeylAssembly
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Compare the self-adjoint annular closure with the one-particle modular
logarithm supplied by the physical representation. No generator-existence
theorem or spectral-cutoff converse is used. -/

noncomputable section
open Complex LinearPMap
open scoped ComplexConjugate

namespace Graviton.FlowComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Differentiating an invariant inner product compares generators on
different domains, with no a priori inclusion of either graph. -/
theorem formalAdjoint_of_common_flow (S B : H →ₗ.[ℂ] H)
    (U : ℝ → H → H) (h0 : ∀ x, U 0 x = x)
    (hinner : ∀ t x y, inner ℂ (U t x) (U t y) = inner ℂ x y)
    (hS : ∀ x : S.domain, HasDerivAt (fun t => U t x) (I • S x) 0)
    (hB : ∀ y : B.domain, HasDerivAt (fun t => U t y) (I • B y) 0) :
    S.IsFormalAdjoint B := by
  intro x y
  have hh := (hS x).inner ℂ (hB y)
  have hc : HasDerivAt (fun t : ℝ => inner ℂ (U t x) (U t y)) 0 0 := by
    simpa only [hinner] using hasDerivAt_const (0 : ℝ) (inner ℂ (x : H) (y : H))
  have e := hh.unique hc
  simp only [h0, inner_smul_left, inner_smul_right, conj_I] at e
  have hz : I * (inner ℂ (x : H) (B y) - inner ℂ (S x) (y : H)) = 0 := by
    linear_combination e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left I_ne_zero)).symm

/-- Convert the derivative in modular time to the derivative in geometric
time, without comparing the two operator domains in advance. -/
theorem rescale_derivative {M U : ℝ → H} {v : H} {c : ℝ} (hc : c ≠ 0)
    (hM : ∀ t, M t = U (c * t)) (hd0 : HasDerivAt M (c • v) 0) :
    HasDerivAt U v 0 := by
  have hi : HasDerivAt (fun s : ℝ => c⁻¹ * s) c⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c⁻¹
  have hd : HasDerivAt M (c • v) (c⁻¹ * 0) := by
    rwa [mul_zero]
  have h := hd.scomp (0 : ℝ) hi
  change HasDerivAt (fun s : ℝ => M (c⁻¹ * s)) (c⁻¹ • (c • v)) 0 at h
  have he : (fun s : ℝ => M (c⁻¹ * s)) = U := by
    funext s
    rw [hM, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [he, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact h

variable [CompleteSpace H]

/-- Self-adjoint operators are maximal symmetric. -/
theorem eq_of_selfAdjoint_le {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hle : A ≤ B) : A = B := by
  refine le_antisymm hle ?_
  have hsym : B.IsFormalAdjoint B := by
    have h := adjoint_isFormalAdjoint hB.dense_domain
    rwa [isSelfAdjoint_def.mp hB] at h
  have hform : A.IsFormalAdjoint B := by
    intro x y
    let x' : B.domain := ⟨x.val, hle.1 x.property⟩
    have hx : A x = B x' := hle.2 rfl
    simpa only [← hx] using hsym x' y
  simpa only [isSelfAdjoint_def.mp hA] using hform.le_adjoint hA.dense_domain

theorem closure_eq_of_common_flow (S B : H →ₗ.[ℂ] H)
    (hSc : IsSelfAdjoint S.closure) (hB : IsSelfAdjoint B)
    (U : ℝ → H → H) (h0 : ∀ x, U 0 x = x)
    (hinner : ∀ t x y, inner ℂ (U t x) (U t y) = inner ℂ x y)
    (hS : ∀ x : S.domain, HasDerivAt (fun t => U t x) (I • S x) 0)
    (hder : ∀ y : B.domain, HasDerivAt (fun t => U t y) (I • B y) 0) :
    S.closure = B := by
  have hle : S ≤ B := by
    simpa only [isSelfAdjoint_def.mp hB] using
      (formalAdjoint_of_common_flow S B U h0 hinner hS hder).symm.le_adjoint hB.dense_domain
  have hBc : B.closure = B :=
    le_antisymm (le_of_le_graph (by
      rw [← hB.isClosed.isClosable.graph_closure_eq_closure_graph,
        hB.isClosed.submodule_topologicalClosure_eq])) B.le_closure
  apply eq_of_selfAdjoint_le hSc hB
  simpa only [hBc] using hB.isClosed.isClosable.closure_mono hle

end Graviton.FlowComparison

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000

local instance (priority := 2000) modularAmbientInner : InnerProductSpace ℂ FourierTensorL2 :=
  inferInstance
local instance (priority := 2000) modularPhysicalInner : InnerProductSpace ℂ PhysicalFourierSpace :=
  physicalFourierSubmodule.innerProductSpace
local instance (priority := 2000) modularPhysicalRealNormed : NormedSpace ℝ PhysicalFourierSpace :=
  inferInstance

/-- One-particle representation inputs of §3, transported to the physical
Fourier Hilbert space. For the intended instance, M is Δ₁^{it} and B is
−log(Δ₁)/(2π). The time conversion is stated separately from the forward
spectral-calculus derivative on the known domain of B. -/
structure OneParticleModularInput {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR) where
  M : ℝ → PhysicalFourierSpace →ₗ[ℂ] PhysicalFourierSpace
  B : PhysicalFourierSpace →ₗ.[ℂ] PhysicalFourierSpace
  selfAdjoint : physicalSelfAdjoint B
  time_eq : ∀ (t : ℝ) (x : PhysicalFourierSpace), M t x = F.U (-(2 * Real.pi) * t) x
  derivative : ∀ x : B.domain, HasDerivAt (fun t => M t x)
    ((-(2 * Real.pi) : ℝ) • (I • B x)) 0

/-- The concrete annular operator closes to the normalized one-particle
modular logarithm, under the stated §3 representation and spectral inputs. -/
theorem OneParticleModularInput.annular_closure_eq {R : ℝ} {hR : 0 < R}
    {F : LocalDiamondFlow R hR} (G : OneParticleModularInput F) :
    (annularOperator R (ne_of_gt hR)).closure = G.B := by
  refine F.annular_closure.1.trans ?_
  exact Graviton.FlowComparison.closure_eq_of_common_flow (H := PhysicalFourierSpace)
    (localSmearGenerator hR) G.B F.localClosure_selfAdjoint G.selfAdjoint
    (fun s x => F.U s x) F.zero F.conservesInner
    (Graviton.LocalFlowGraph.generator_deriv_zero (H := PhysicalFourierSpace)
      (realSmear R) (derivativeSmear hR) F.U F.deriv)
    (fun x => Graviton.FlowComparison.rescale_derivative (H := PhysicalFourierSpace)
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero))
      (fun t => G.time_eq t x) (G.derivative x))

#print axioms OneParticleModularInput.annular_closure_eq

end Graviton.SchwartzFourier
