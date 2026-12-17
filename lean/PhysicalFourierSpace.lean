import FreeFieldPairing

/-! The Hilbert completion of the annular TT Fourier core, with the
same inner product as the ambient componentwise Fourier space. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Graviton.SchwartzFourier

def physicalFourierCore : Set FourierTensorL2 :=
  {v | ∃ T : CoreTensor, TT (pack T).val ∧ coreFourierL2 T = v}

def physicalFourierSubmodule : Submodule ℂ FourierTensorL2 :=
  (Submodule.span ℂ physicalFourierCore).topologicalClosure

abbrev PhysicalFourierSpace := ↥physicalFourierSubmodule

instance : CompleteSpace PhysicalFourierSpace :=
  (Submodule.span ℂ physicalFourierCore).isClosed_topologicalClosure.completeSpace_coe

def physicalFourierEmbed : PhysicalFourierSpace →ₗᵢ[ℂ] FourierTensorL2 where
  toLinearMap := physicalFourierSubmodule.subtype
  norm_map' _ := rfl

theorem coreFourierL2_mem_physical (T : CoreTensor) (hT : TT (pack T).val) :
    coreFourierL2 T ∈ physicalFourierSubmodule :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨T, hT, rfl⟩)

def physicalCoreVector (T : CoreTensor) (hT : TT (pack T).val) : PhysicalFourierSpace :=
  ⟨coreFourierL2 T, coreFourierL2_mem_physical T hT⟩

theorem timeSmearingL2_mem_physical (P Q : SpacetimeTensor)
    (hP : SymmetricTests P) (hQ : SymmetricTests Q) :
    timeSmearingL2 P Q hP hQ ∈ physicalFourierSubmodule := by
  obtain ⟨T, hY, hTT, hlim⟩ := symmetricTimeSmearing_graph_approx 1 one_ne_zero P Q hP hQ
  have hh : Tendsto (fun n => coreFourierL2 (T n)) atTop (𝓝 (timeSmearingL2 P Q hP hQ)) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  exact (Submodule.span ℂ physicalFourierCore).isClosed_topologicalClosure.mem_of_tendsto hh
    (Eventually.of_forall fun n => coreFourierL2_mem_physical _ (hTT n))

def physicalSmearing (P Q : SpacetimeTensor) (hP : SymmetricTests P) (hQ : SymmetricTests Q) :
    PhysicalFourierSpace :=
  ⟨timeSmearingL2 P Q hP hQ, timeSmearingL2_mem_physical P Q hP hQ⟩

theorem physicalSmearing_real_pairing {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    (he : RealTests φ.e) (hb : RealTests φ.b) (u : CoreTensor) (hu : TT (pack u).val) :
    (chartSmear φ.e φ.b (Graviton.CurvaturePairing.realChart (freeElectricReal u))
      (Graviton.CurvaturePairing.realChart (freeMagneticReal u))).re =
    (inner ℂ (physicalSmearing φ.e φ.b φ.symE φ.symB) (physicalCoreVector u hu)).re :=
  localTest_real_pairing φ he hb u hu

#print axioms timeSmearingL2_mem_physical
#print axioms physicalSmearing_real_pairing


/-- Both components of the annular graph approximation live in the
Hilbert completion, so convergence also holds in that space. -/
theorem physicalSmearing_graph_approx (R : ℝ) (hR : R ≠ 0)
    (P Q : SpacetimeTensor) (hP : SymmetricTests P) (hQ : SymmetricTests Q) :
    ∃ (T : ℕ → CoreTensor) (hTT : ∀ n, TT (pack (T n)).val) (y : PhysicalFourierSpace),
      Tendsto (fun n => (physicalCoreVector (T n) (hTT n),
        physicalCoreVector (kCore R hR (T n)) (kCore_TT R hR _ (hTT n)))) atTop
        (𝓝 (physicalSmearing P Q hP hQ, y)) := by
  obtain ⟨T, hY, hTT, hlim⟩ := symmetricTimeSmearing_graph_approx R hR P Q hP hQ
  let Y : FourierTensorL2 := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
    (hY i j).toLp (fun ξ => kFourierExpr R (timeSmearedCurvature P Q) ξ i j)))
  have hsnd : Tendsto (fun n => coreFourierL2 (kCore R hR (T n))) atTop (𝓝 Y) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hfst : Tendsto (fun n => coreFourierL2 (T n)) atTop (𝓝 (timeSmearingL2 P Q hP hQ)) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hy : Y ∈ physicalFourierSubmodule :=
    (Submodule.span ℂ physicalFourierCore).isClosed_topologicalClosure.mem_of_tendsto hsnd
      (Eventually.of_forall fun n => coreFourierL2_mem_physical _ (kCore_TT R hR _ (hTT n)))
  refine ⟨T, hTT, ⟨Y, hy⟩, ?_⟩
  exact (tendsto_subtype_rng.mpr hfst).prodMk_nhds (tendsto_subtype_rng.mpr hsnd)

#print axioms physicalSmearing_graph_approx

end Graviton.SchwartzFourier
