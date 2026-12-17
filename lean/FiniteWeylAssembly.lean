import FiniteWeylVariation
import RealCanonicalData
import PhysicalFlowAssembly
import InfinitesimalWeylTranspose

/-! The finite Weyl variation fills the comparison structure on the
entire complex annular TT core. The differentiated spacetime transpose
then gives the closure theorem relative to the physical representation. -/
noncomputable section
open Graviton.CurvaturePairing
namespace Graviton.SchwartzFourier

theorem exists_finiteWeylVariation_on_core {R : ℝ} (hR : R ≠ 0)
    (u : CoreTensor) (hu : TT (pack u).val) :
    ∃ F : PhysicalVariation R hR u,
      F.VE = finiteWeylElectricVariation R u ∧ F.VB = finiteWeylMagneticVariation R u := by
  obtain ⟨h,P,hh,hP,hr,pr,he⟩ := exists_realCanonicalData u hu
  subst u
  exact ⟨physicalVariation_of_finiteWeyl hR h P hh hP hr pr,rfl,rfl⟩

def finiteWeylVariation_on_core {R : ℝ} (hR : R ≠ 0)
    (u : CoreTensor) (hu : TT (pack u).val) : PhysicalVariation R hR u :=
  (exists_finiteWeylVariation_on_core hR u hu).choose

theorem finiteWeylVariation_on_core_fields {R : ℝ} (hR : R ≠ 0)
    (u : CoreTensor) (hu : TT (pack u).val) :
    (finiteWeylVariation_on_core hR u hu).VE = finiteWeylElectricVariation R u ∧
    (finiteWeylVariation_on_core hR u hu).VB = finiteWeylMagneticVariation R u :=
  (exists_finiteWeylVariation_on_core hR u hu).choose_spec

theorem LocalDiamondFlow.annular_closure_of_finiteWeyl_transpose {R : ℝ} {hR : 0 < R}
    (F : LocalDiamondFlow R hR)
    (hDual : ∀ (φ : RealLocalizedTest R) (u : CoreTensor), TT (pack u).val →
      chartSmear φ.1.e φ.1.b (realChart (finiteWeylElectricVariation R u))
          (realChart (finiteWeylMagneticVariation R u)) =
        chartSmear (finiteLocalizedTestFirst hR φ.1).e (finiteLocalizedTestFirst hR φ.1).b
          (realChart (freeElectricReal u)) (realChart (freeMagneticReal u))) :
    (annularOperator R (ne_of_gt hR)).closure = (localSmearGenerator hR).closure ∧
      physicalSelfAdjoint (annularOperator R (ne_of_gt hR)).closure := by
  apply F.annular_closure_of_variation (finiteWeylVariation_on_core (ne_of_gt hR))
  intro φ u hu
  obtain ⟨he,hb⟩ := finiteWeylVariation_on_core_fields (ne_of_gt hR) u hu
  rw [he,hb]
  exact hDual φ u hu

/-- §6's concrete closure statement, relative only to the physical
representation's inner-product-preserving covariant flow and local density. -/
theorem LocalDiamondFlow.annular_closure {R : ℝ} {hR : 0 < R} (F : LocalDiamondFlow R hR) :
    (annularOperator R (ne_of_gt hR)).closure = (localSmearGenerator hR).closure ∧
      physicalSelfAdjoint (annularOperator R (ne_of_gt hR)).closure :=
  F.annular_closure_of_finiteWeyl_transpose
    (fun φ u _ => finiteWeyl_free_chart_transpose hR φ.1 φ.2 u)

#print axioms LocalDiamondFlow.annular_closure

end Graviton.SchwartzFourier
