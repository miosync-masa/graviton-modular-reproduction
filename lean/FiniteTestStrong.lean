import FiniteCurvatureTests
import FiniteTestTaylor

/-! Strong differentiability of the explicit finite localized test
formula after curvature smearing. Covariance is a separate question. -/

noncomputable section
open scoped ContDiff SchwartzMap Topology
open Set Filter MeasureTheory Graviton.Axis
open Graviton.CurvaturePairing

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 650000

variable {R : ℝ}

def finiteTestPathComponent (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (m : Bool) (i j : Axis) (z : ℝ × SpacetimeFrequency) : ℂ :=
  if m then (finiteLocalizedTest hR φ z.1).b i j z.2
  else (finiteLocalizedTest hR φ z.1).e i j z.2

theorem finiteTestPathComponent_smooth (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (m : Bool) (i j : Axis) : ContDiff ℝ ∞ (finiteTestPathComponent hR φ m i j) := by
  cases m
  · exact (finiteLocalizedTest_joint_smooth hR φ i j).1
  · exact (finiteLocalizedTest_joint_smooth hR φ i j).2

private def finiteFirstRaw (hR : 0 < R) (φ : LocalTestPair (chartDiamond R))
    (m : Bool) (i j : Axis) (w : SpacetimeFrequency) : ℂ :=
  jointPartial parameterDir (finiteTestPathComponent hR φ m i j) (0,w)

private theorem finiteFirstRaw_support_of_common (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (m : Bool) (i j : Axis)
    {J : Set SpacetimeFrequency} (hJ : IsClosed J)
    (hs : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ i j,
      tsupport ((finiteLocalizedTest hR φ s).e i j : SpacetimeFrequency → ℂ) ⊆ J ∧
      tsupport ((finiteLocalizedTest hR φ s).b i j : SpacetimeFrequency → ℂ) ⊆ J) :
    tsupport (finiteFirstRaw hR φ m i j) ⊆ J := by
  apply closure_minimal _ hJ
  intro w hw
  by_contra hn
  have hh : Ioo (-1 : ℝ) 1 ×ˢ Jᶜ ∈ 𝓝 ((0 : ℝ),w) :=
    (isOpen_Ioo.prod hJ.isOpen_compl).mem_nhds ⟨by norm_num, hn⟩
  have he : finiteTestPathComponent hR φ m i j =ᶠ[𝓝 ((0 : ℝ),w)] (fun _ => 0) := by
    filter_upwards [hh] with z hz
    obtain ⟨hE,hB⟩ := hs z.1 ⟨hz.1.1.le,hz.1.2.le⟩ i j
    have he := image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hE h))
    have hb := image_eq_zero_of_notMem_tsupport (fun h => hz.2 (hB h))
    cases m
    · exact he
    · exact hb
  apply hw
  unfold finiteFirstRaw jointPartial
  rw [he.fderiv_eq]
  simp

private theorem finiteFirstRaw_compact_inside (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (m : Bool) (i j : Axis) :
    HasCompactSupport (finiteFirstRaw hR φ m i j) ∧
      tsupport (finiteFirstRaw hR φ m i j) ⊆ chartDiamond R := by
  obtain ⟨J,hJ,hJU,hs⟩ := finiteLocalizedTest_uniform_support hR φ 1
  have hsub := finiteFirstRaw_support_of_common hR φ m i j hJ.isClosed hs
  exact ⟨hJ.of_isClosed_subset isClosed_closure hsub,hsub.trans hJU⟩

private def finiteFirstComponent (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (m : Bool) (i j : Axis) : SpacetimeSchwartz :=
  compactSpacetimeTest (finiteFirstRaw hR φ m i j)
    ((jointPartial_smooth (finiteTestPathComponent_smooth hR φ m i j) parameterDir).comp
      (contDiff_const.prodMk contDiff_id)) (finiteFirstRaw_compact_inside hR φ m i j).1

private theorem finiteFirstComponent_symmetric (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (m : Bool) (i j : Axis) :
    finiteFirstComponent hR φ m i j = finiteFirstComponent hR φ m j i := by
  have hh : finiteTestPathComponent hR φ m i j = finiteTestPathComponent hR φ m j i := by
    funext z
    unfold finiteTestPathComponent
    split
    · rw [(finiteLocalizedTest hR φ z.1).symB i j]
    · rw [(finiteLocalizedTest hR φ z.1).symE i j]
  ext w
  change finiteFirstRaw hR φ m i j w = finiteFirstRaw hR φ m j i w
  unfold finiteFirstRaw
  rw [hh]

/-- The derivative at zero as a real-time derivative of the finite
test components, packaged as a localized Schwartz test. -/
def finiteLocalizedTestFirst (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) : LocalTestPair (chartDiamond R) where
  e := finiteFirstComponent hR φ false
  b := finiteFirstComponent hR φ true
  symE := finiteFirstComponent_symmetric hR φ false
  symB := finiteFirstComponent_symmetric hR φ true
  compactE i j := (finiteFirstRaw_compact_inside hR φ false i j).1
  compactB i j := (finiteFirstRaw_compact_inside hR φ true i j).1
  insideE i j := (finiteFirstRaw_compact_inside hR φ false i j).2
  insideB i j := (finiteFirstRaw_compact_inside hR φ true i j).2

theorem finiteLocalizedTestFirst_component_deriv (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (i j : Axis) (w : SpacetimeFrequency) :
    HasDerivAt (fun s => (finiteLocalizedTest hR φ s).e i j w)
      ((finiteLocalizedTestFirst hR φ).e i j w) 0 ∧
    HasDerivAt (fun s => (finiteLocalizedTest hR φ s).b i j w)
      ((finiteLocalizedTestFirst hR φ).b i j w) 0 :=
  ⟨jointPartial_parameter_hasDerivAt (finiteTestPathComponent_smooth hR φ false i j) 0 w,
   jointPartial_parameter_hasDerivAt (finiteTestPathComponent_smooth hR φ true i j) 0 w⟩

theorem finiteLocalizedTestFirst_real (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) : (finiteLocalizedTestFirst hR φ).IsReal := by
  constructor <;> intro i j w
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (finiteLocalizedTestFirst_component_deriv hR φ i j w).1
    have he : (fun s => Complex.imCLM ((finiteLocalizedTest hR φ s).e i j w)) = fun _ => 0 :=
      funext fun s => (finiteLocalizedTest_real hR φ s).1 i j w
    simp only [Function.comp_def, he] at h
    exact h.unique (hasDerivAt_const 0 (0 : ℝ))
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (finiteLocalizedTestFirst_component_deriv hR φ i j w).2
    have he : (fun s => Complex.imCLM ((finiteLocalizedTest hR φ s).b i j w)) = fun _ => 0 :=
      funext fun s => (finiteLocalizedTest_real hR φ s).2 i j w
    simp only [Function.comp_def, he] at h
    exact h.unique (hasDerivAt_const 0 (0 : ℝ))

theorem finiteLocalizedTest_smearing_hasDerivAt_zero (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) :
    HasDerivAt (fun s =>
      physicalSmearing (finiteLocalizedTest hR φ s).e (finiteLocalizedTest hR φ s).b
        (finiteLocalizedTest hR φ s).symE (finiteLocalizedTest hR φ s).symB)
      (physicalSmearing (finiteLocalizedTestFirst hR φ).e (finiteLocalizedTestFirst hR φ).b
        (finiteLocalizedTestFirst hR φ).symE (finiteLocalizedTestFirst hR φ).symB) 0 := by
  obtain ⟨J,hJ,_,hs⟩ := finiteLocalizedTest_uniform_support hR φ 1
  have hE (i j : Axis) := compactTaylorData_of_joint (a := 1)
    (F := fun s => (finiteLocalizedTest hR φ s).e i j)
    (d := (finiteLocalizedTestFirst hR φ).e i j) hJ
    (fun s ht => (hs s ht i j).1)
    (finiteFirstRaw_support_of_common hR φ false i j hJ.isClosed hs)
    (finiteLocalizedTest_joint_smooth hR φ i j).1 (fun _ => rfl)
  have hB (i j : Axis) := compactTaylorData_of_joint (a := 1)
    (F := fun s => (finiteLocalizedTest hR φ s).b i j)
    (d := (finiteLocalizedTestFirst hR φ).b i j) hJ
    (fun s ht => (hs s ht i j).2)
    (finiteFirstRaw_support_of_common hR φ true i j hJ.isClosed hs)
    (finiteLocalizedTest_joint_smooth hR φ i j).2 (fun _ => rfl)
  exact physicalSmearing_hasDerivAt_zero_of_compact_Taylor _ _ one_pos
    (fun i j => (hE i j).1.some) (fun i j => (hB i j).1.some)
    (fun i j => (hE i j).2.some) (fun i j => (hB i j).2.some)

#print axioms finiteLocalizedTest_smearing_hasDerivAt_zero

end Graviton.SchwartzFourier
