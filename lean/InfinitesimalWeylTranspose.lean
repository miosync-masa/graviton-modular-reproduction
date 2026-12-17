import FiniteWeylVariation
import CompactParameterIntegral

/-! Differentiate the finite integral transpose on a common compact set. -/
noncomputable section
open scoped SchwartzMap ContDiff Topology
open Set MeasureTheory Filter Complex Graviton.Axis Graviton.CurvaturePairing
open Graviton.ConformalVariation
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 600000

private abbrev Tube (R : ℝ) : Set (ℝ × SpacetimeFrequency) := univ ×ˢ chartDiamond R

private def chartToEventTube (z : ℝ × SpacetimeFrequency) : ℝ × Event := (z.1,eventCoords z.2)

private theorem chartToEventTube_smooth : ContDiff ℝ ∞ chartToEventTube :=
  contDiff_fst.prodMk (eventCoords.contDiff.comp contDiff_snd)

private theorem chartToEventTube_maps (R : ℝ) : MapsTo chartToEventTube (Tube R) (finiteEventTube R) :=
  fun _ h => h

private theorem chartField_joint_C1 {R : ℝ} (hR : 0 < R) {W : ChartField}
    (hW : ChartC1 W) (i j : Axis) :
    ContDiffOn ℝ 1 (fun z : ℝ × SpacetimeFrequency => chartFiniteField R z.1 W z.2 i j) (Tube R) := by
  have hscale : ContDiffOn ℝ 1 (fun z : ℝ × SpacetimeFrequency => (chartScale R z.1 z.2 : ℂ)) (Tube R) := by
    have h : ContDiffOn ℝ ∞
        ((fun q : ℝ × Event => diamondScale R (flowParameter q.1) q.2) ∘ chartToEventTube) (Tube R) :=
      (diamondScale_joint_smoothOn hR).comp chartToEventTube_smooth.contDiffOn (chartToEventTube_maps R)
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (h.of_le (by simp))
  have hs (a b : Axis) : ContDiffOn ℝ 1
      (fun z : ℝ × SpacetimeFrequency => finiteSpin R z.1 (eventCoords z.2) a b) (Tube R) := by
    have h : ContDiffOn ℝ ∞
        ((fun q : ℝ × Event => finiteSpin R q.1 q.2 a b) ∘ chartToEventTube) (Tube R) :=
      (finiteSpin_joint_smoothOn hR a b).comp chartToEventTube_smooth.contDiffOn (chartToEventTube_maps R)
    exact h.of_le (by simp)
  have hv (a b : Axis) : ContDiffOn ℝ 1
      (fun z : ℝ × SpacetimeFrequency => W (chartFinite R z.1 z.2) a b) (Tube R) :=
    (hW a b).comp_contDiffOn ((chartFinite_joint_smoothOn hR).of_le (by simp))
  have h (a b : Axis) := ((hs i a).mul (hv a b)).mul (hs j b)
  exact (hscale.pow 3).mul ((((h x x).add (h x y)).add (h x z)).add
    (((h y x).add (h y y)).add (h y z)) |>.add (((h z x).add (h z y)).add (h z z)))

private theorem cContract_joint_C1 {R : ℝ} {S T : ℝ × SpacetimeFrequency → Tensor ℂ}
    (hS : ∀ i j, ContDiffOn ℝ 1 (fun z => S z i j) (Tube R))
    (hT : ∀ i j, ContDiffOn ℝ 1 (fun z => T z i j) (Tube R)) :
    ContDiffOn ℝ 1 (fun z => cContract (S z) (T z)) (Tube R) := by
  have h (a b : Axis) := (hS a b).mul (hT a b)
  exact (((h x x).add (h x y)).add (h x z)).add
    (((h y x).add (h y y)).add (h y z)) |>.add (((h z x).add (h z y)).add (h z z))

private theorem cContract_deriv_left {S : ℝ → Tensor ℂ} {D T : Tensor ℂ}
    (h : ∀ i j, HasDerivAt (fun s => S s i j) (D i j) 0) :
    HasDerivAt (fun s => cContract (S s) T) (cContract D T) 0 := by
  have h' (a b : Axis) := (h a b).mul_const (T a b)
  exact (((h' x x).add (h' x y)).add (h' x z)).add
    (((h' y x).add (h' y y)).add (h' y z)) |>.add (((h' z x).add (h' z y)).add (h' z z))

private theorem cContract_deriv_right {S : Tensor ℂ} {T : ℝ → Tensor ℂ} {D : Tensor ℂ}
    (h : ∀ i j, HasDerivAt (fun s => T s i j) (D i j) 0) :
    HasDerivAt (fun s => cContract S (T s)) (cContract S D) 0 := by
  have h' (a b : Axis) := (h a b).const_mul (S a b)
  exact (((h' x x).add (h' x y)).add (h' x z)).add
    (((h' y x).add (h' y y)).add (h' y z)) |>.add (((h' z x).add (h' z y)).add (h' z z))

private theorem finiteComplexTest_deriv {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (w : SpacetimeFrequency) (i j : Axis) :
    HasDerivAt (fun s => finiteComplexTest R s φ w i j)
      (complexCurvatureTest (finiteLocalizedTestFirst hR φ) w i j) 0 := by
  have he : (fun s => complexCurvatureTest (finiteLocalizedTest hR φ s) w i j) =
      fun s => finiteComplexTest R s φ w i j :=
    funext fun s => congrFun (congrFun (finiteLocalizedTest_complex hR φ s w) i) j
  rw [← he]
  have h := finiteLocalizedTestFirst_component_deriv hR φ i j w
  exact h.1.sub (h.2.const_mul I)

private theorem parameterPart_of_deriv {R : ℝ} {J : ℝ × SpacetimeFrequency → ℂ}
    (hR : IsOpen (chartDiamond R)) (hJ : ContDiffOn ℝ 1 J (Tube R))
    {w : SpacetimeFrequency} (hw : w ∈ chartDiamond R) {v : ℂ}
    (hv : HasDerivAt (fun s => J (s,w)) v 0) :
    jointPartial parameterDir J (0,w) = v := by
  have ho : IsOpen (Tube R) := isOpen_univ.prod hR
  have hm : ((0 : ℝ),w) ∈ Tube R := ⟨Set.mem_univ _,hw⟩
  have hd := (hJ.contDiffAt (ho.mem_nhds hm)).differentiableAt le_rfl
  exact (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 w))).unique hv

private theorem integral_jointPartial_compact {R : ℝ} {K : Set SpacetimeFrequency}
    {F : ℝ × SpacetimeFrequency → ℂ} (hF : ContDiffOn ℝ 1 F (Tube R))
    (hK : IsCompact K) (hKD : K ⊆ chartDiamond R) :
    IntegrableOn (fun w => jointPartial parameterDir F (0,w)) K := by
  have ho : IsOpen (Tube R) := isOpen_univ.prod (chartDiamond_isOpen R)
  have hc : ContinuousOn (jointPartial parameterDir F) (Tube R) :=
    (hF.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const
  exact (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw =>
    ⟨Set.mem_univ _,hKD hw⟩)).integrableOn_compact hK

private theorem compact_real_derivatives_equal {R : ℝ} {K : Set SpacetimeFrequency}
    {L U : ℝ × SpacetimeFrequency → ℂ} {dL dU : SpacetimeFrequency → ℂ}
    (hK : IsCompact K) (hKD : K ⊆ chartDiamond R)
    (hL : ContDiffOn ℝ 1 L (Tube R)) (hU : ContDiffOn ℝ 1 U (Tube R))
    (hdl : ∀ w, HasDerivAt (fun s => L (s,w)) (dL w) 0)
    (hdu : ∀ w, HasDerivAt (fun s => U (s,w)) (dU w) 0)
    (hEq : (fun s : ℝ => ∫ w in K, L (s,w)) =ᶠ[𝓝 0] (fun s => ∫ w in K, U (s,w))) :
    (∫ w in K, (dL w).re) = ∫ w in K, (dU w).re := by
  have ho := chartDiamond_isOpen R
  have pL := compact_parameter_integral_deriv ho hK hKD hL
  have pU := compact_parameter_integral_deriv ho hK hKD hU
  have hLe : (∫ w in K, jointPartial parameterDir L (0,w)) = ∫ w in K, dL w :=
    setIntegral_congr_fun hK.measurableSet (fun w hw => parameterPart_of_deriv ho hL (hKD hw) (hdl w))
  have hUe : (∫ w in K, jointPartial parameterDir U (0,w)) = ∫ w in K, dU w :=
    setIntegral_congr_fun hK.measurableSet (fun w hw => parameterPart_of_deriv ho hU (hKD hw) (hdu w))
  rw [hLe] at pL
  rw [hUe] at pU
  have hder := (pL.congr_of_eventuallyEq hEq.symm).unique pU
  have hLi : IntegrableOn dL K := (integral_jointPartial_compact hL hK hKD).congr
    ((ae_restrict_mem hK.measurableSet).mono fun w hw => parameterPart_of_deriv ho hL (hKD hw) (hdl w))
  have hUi : IntegrableOn dU K := (integral_jointPartial_compact hU hK hKD).congr
    ((ae_restrict_mem hK.measurableSet).mono fun w hw => parameterPart_of_deriv ho hU (hKD hw) (hdu w))
  exact (Complex.reCLM.integral_comp_comm hLi).trans
    ((congrArg Complex.reCLM hder).trans (Complex.reCLM.integral_comp_comm hUi).symm)

theorem infinitesimalWeyl_integral_transpose {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (E B : SpacetimeFrequency → Tensor ℝ)
    (hW : ChartC1 (fun w => selfDual (E w) (B w))) :
    (∫ w in chartDiamond R,
      (cContract (complexCurvatureTest (finiteLocalizedTestFirst hR φ) w) (selfDual (E w) (B w))).re) =
      ∫ w in chartDiamond R,
        (cContract (complexCurvatureTest φ w) (weylVariation R (fun z => selfDual (E z) (B z)) w)).re := by
  let W : ChartField := fun w => selfDual (E w) (B w)
  let L : ℝ × SpacetimeFrequency → ℂ := fun z => cContract (finiteComplexTest R z.1 φ z.2) (W z.2)
  let U : ℝ × SpacetimeFrequency → ℂ := fun z => cContract (complexCurvatureTest φ z.2)
    (chartFiniteField R z.1 W z.2)
  let dL : SpacetimeFrequency → ℂ := fun w =>
    cContract (complexCurvatureTest (finiteLocalizedTestFirst hR φ) w) (W w)
  let dU : SpacetimeFrequency → ℂ := fun w => cContract (complexCurvatureTest φ w) (weylVariation R W w)
  have hL : ContDiffOn ℝ 1 L (Tube R) := cContract_joint_C1
    (S := fun z => finiteComplexTest R z.1 φ z.2) (T := fun z => W z.2)
    (fun i j => ((finiteComplexTest_smooth hR φ i j).of_le (by simp)).contDiffOn)
    (fun i j => ((hW i j).comp contDiff_snd).contDiffOn)
  have hU : ContDiffOn ℝ 1 U (Tube R) := cContract_joint_C1
    (S := fun z => complexCurvatureTest φ z.2) (T := fun z => chartFiniteField R z.1 W z.2)
    (fun i j => ((((φ.e i j).smooth'.comp contDiff_snd)).sub
      (contDiff_const.mul ((φ.b i j).smooth'.comp contDiff_snd))).of_le (by simp) |>.contDiffOn)
    (chartField_joint_C1 hR hW)
  have hdl (w : SpacetimeFrequency) : HasDerivAt (fun s => L (s,w)) (dL w) 0 :=
    cContract_deriv_left (S := fun s => finiteComplexTest R s φ w)
      (D := complexCurvatureTest (finiteLocalizedTestFirst hR φ) w) (T := W w)
      (fun i j => finiteComplexTest_deriv hR φ w i j)
  have hdu (w : SpacetimeFrequency) : HasDerivAt (fun s => U (s,w)) (dU w) 0 :=
    cContract_deriv_right (S := complexCurvatureTest φ w) (T := fun s => chartFiniteField R s W w)
      (D := weylVariation R W w) (fun i j => weylVariation_is_derivative hR.ne' W w
      (fun a b => (hW a b).differentiable (by decide) w) i j)
  obtain ⟨K,hK,hKD,hK0⟩ := finiteComplexTest_local_uniform_support hR φ 1
  have hL0 (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) (w : SpacetimeFrequency) (hw : w ∉ K) : L (s,w) = 0 := by
    have he : finiteComplexTest R s φ w = 0 := funext fun i => funext fun j =>
      Function.notMem_support.mp (fun h => hw (hK0 s hs i j h))
    simp [L,he,cContract,sum3]
  have hU0 (s : ℝ) (w : SpacetimeFrequency) (hw : w ∉ K) : U (s,w) = 0 := by
    have he : complexCurvatureTest φ w = 0 := funext fun i => funext fun j => by
      rw [← finiteComplexTest_zero φ w i j]
      exact Function.notMem_support.mp (fun h => hw (hK0 0 (by norm_num) i j h))
    simp [U,he,cContract,sum3]
  have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hdl0 (w : SpacetimeFrequency) (hw : w ∉ K) : dL w = 0 := by
    have he : (fun s => L (s,w)) =ᶠ[𝓝 0] (fun _ => 0) :=
      (show ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (-1 : ℝ) 1 from hI).mono
        (fun s hs => hL0 s hs w hw)
    exact ((hdl w).congr_of_eventuallyEq he.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hdu0 (w : SpacetimeFrequency) (hw : w ∉ K) : dU w = 0 := by
    have he : (fun s => U (s,w)) = fun _ => 0 := funext fun s => hU0 s w hw
    have hd := hdu w
    rw [he] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have ho := chartDiamond_isOpen R
  have hEq : (fun s => ∫ w in K, L (s,w)) =ᶠ[𝓝 0] (fun s => ∫ w in K, U (s,w)) := by
    filter_upwards [hI] with s hs
    rw [← setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hKD
      (fun w hw => hL0 s hs w hw.2),
      ← setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hKD (fun w hw => hU0 s w hw.2)]
    exact finiteTest_integral_transpose hR φ W s
  change (∫ w in chartDiamond R, (dL w).re) = ∫ w in chartDiamond R, (dU w).re
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hKD (fun w hw => by
      rw [hdl0 w hw.2,zero_re]),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hKD (fun w hw => by
      rw [hdu0 w hw.2,zero_re])]
  exact compact_real_derivatives_equal (L := L) (U := U) (dL := dL) (dU := dU) hK hKD hL hU hdl hdu hEq

private theorem complexTest_contract_real {R : ℝ} (φ : LocalTestPair (chartDiamond R))
    (hφ : φ.IsReal) (W : ChartField) (w : SpacetimeFrequency) :
    ((cContract (complexCurvatureTest φ w) (W w)).re : ℂ) =
       cContract (evalTests φ.e w) (fun i j => ((W w i j).re : ℂ)) +
       cContract (evalTests φ.b w) (fun i j => ((W w i j).im : ℂ)) := by
  apply Complex.ext <;>
    simp [cContract, complexCurvatureTest, evalTests, sum3, Complex.mul_re, Complex.mul_im,
      hφ.1, hφ.2]; ring

theorem realChartSmear_eq_realContractIntegral {R : ℝ} (φ : LocalTestPair (chartDiamond R))
    (hφ : φ.IsReal) (W : ChartField) :
    chartSmear φ.e φ.b (fun w i j => ((W w i j).re : ℂ)) (fun w i j => ((W w i j).im : ℂ)) =
      ((∫ w in chartDiamond R, (cContract (complexCurvatureTest φ w) (W w)).re) : ℂ) := by
  unfold chartSmear
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Eventually.of_forall fun w => (complexTest_contract_real φ hφ W w).symm)
  · intro w hw
    have he (i j : Axis) : φ.e i j w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hw (φ.insideE i j h))
    have hb (i j : Axis) : φ.b i j w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hw (φ.insideB i j h))
    simp [cContract, complexCurvatureTest, sum3, he, hb]

theorem finiteWeyl_free_chart_transpose {R : ℝ} (hR : 0 < R)
    (φ : LocalTestPair (chartDiamond R)) (hφ : φ.IsReal) (u : CoreTensor) :
    chartSmear φ.e φ.b (realChart (finiteWeylElectricVariation R u))
        (realChart (finiteWeylMagneticVariation R u)) =
      chartSmear (finiteLocalizedTestFirst hR φ).e (finiteLocalizedTestFirst hR φ).b
        (realChart (freeElectricReal u)) (realChart (freeMagneticReal u)) := by
  have h := infinitesimalWeyl_integral_transpose hR φ
    (fun w => freeElectricReal u (eventCoords w).1 (eventCoords w).2)
    (fun w => freeMagneticReal u (eventCoords w).1 (eventCoords w).2)
    (fun i j => (freeSelfDual_C2 u i j).of_le (by norm_num))
  have eVE : realChart (finiteWeylElectricVariation R u) =
      (fun w i j => ((weylVariation R (freeSelfDual u) w i j).re : ℂ)) := by
    funext w i j
    simp only [realChart, finiteWeylElectricVariation, eventToChart_eventCoords, Prod.mk.eta]
  have eVB : realChart (finiteWeylMagneticVariation R u) =
      (fun w i j => ((weylVariation R (freeSelfDual u) w i j).im : ℂ)) := by
    funext w i j
    simp only [realChart, finiteWeylMagneticVariation, eventToChart_eventCoords, Prod.mk.eta]
  rw [eVE,eVB,realChartSmear_eq_realContractIntegral φ hφ (weylVariation R (freeSelfDual u))]
  have eE : realChart (freeElectricReal u) = fun w i j => ((freeSelfDual u w i j).re : ℂ) := by
    funext w i j
    simp [realChart, freeSelfDual, selfDual, Complex.mul_re]
  have eB : realChart (freeMagneticReal u) = fun w i j => ((freeSelfDual u w i j).im : ℂ) := by
    funext w i j
    simp [realChart, freeSelfDual, selfDual, Complex.mul_im]
  rw [eE,eB,realChartSmear_eq_realContractIntegral (finiteLocalizedTestFirst hR φ)
    (finiteLocalizedTestFirst_real hR φ) (freeSelfDual u)]
  simp only [integral_complex_ofReal]
  exact congrArg ((↑) : ℝ → ℂ) h.symm

#print axioms finiteWeyl_free_chart_transpose
end Graviton.SchwartzFourier
