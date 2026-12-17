import FiniteWeylDerivative
import PhysicalLocalPairing
import AnnularPhysicalOperator

/-! The actual infinitesimal variation of finite Weyl transport.
Its regularity is inherited from the free cone waves, not assumed. -/
noncomputable section
open scoped ContDiff SchwartzMap
open Complex Graviton.Axis Graviton.CurvaturePairing Graviton.ConformalVariation
open Graviton.CurvatureEnergy Graviton.ConformalCoreSlice Graviton.LocalEnergy
namespace Graviton.SchwartzFourier

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000

private def variationChartCLM : Event →L[ℝ] SpacetimeFrequency :=
  LinearMap.toContinuousLinearMap {
    toFun := eventToChart
    map_add' := fun _ _ => Prod.ext rfl (by ext a; rfl)
    map_smul' := fun _ _ => Prod.ext rfl (by ext a; rfl) }

def weylVariation (R : ℝ) (W : ChartField) : ChartField := fun w i j =>
  3*((-(eventCoords w).1/R : ℝ) : ℂ) * W w i j +
    (fderiv ℝ (fun u => W u i j) w (eventToChart (diamondVelocity R (eventCoords w))) +
      fieldSpinDerivative R w (W w) i j)

theorem weylVariation_is_derivative {R : ℝ} (hR : R ≠ 0)
    (W : ChartField) (w : SpacetimeFrequency) (hW : ∀ a b, DifferentiableAt ℝ (fun u => W u a b) w)
    (i j : Axis) :
    HasDerivAt (fun s => chartFiniteField R s W w i j) (weylVariation R W w i j) 0 :=
  chartFiniteField_fderiv_along_velocity hR W w hW i j

private theorem diamondVelocity_smooth (R : ℝ) : ContDiff ℝ ∞ (diamondVelocity R) := by
  have hq : ContDiff ℝ ∞ (sqLength : Position → ℝ) :=
    (((contDiff_apply ℝ ℝ x).pow 2).add ((contDiff_apply ℝ ℝ y).pow 2)).add
      ((contDiff_apply ℝ ℝ z).pow 2)
  have h1 : ContDiff ℝ ∞ (fun q : Event => (R^2-q.1^2-sqLength q.2)/(2*R)) :=
    ((contDiff_const.sub (contDiff_fst.pow 2)).sub (hq.comp contDiff_snd)).div_const _
  have h2 : ContDiff ℝ ∞ (fun q : Event => (-q.1/R) • q.2) :=
    (contDiff_fst.neg.div_const R).smul contDiff_snd
  exact h1.prodMk h2

private theorem spinVelocity_smooth (R : ℝ) (i j : Axis) :
    ContDiff ℝ ∞ (fun w : SpacetimeFrequency => spinVelocity R (eventCoords w) i j) := by
  have h (a : Axis) : ContDiff ℝ ∞ (fun w : SpacetimeFrequency =>
      ((eventCoords w).2 a/R : ℝ)) :=
    (((contDiff_apply ℝ ℝ a).comp contDiff_snd).comp eventCoords.contDiff).div_const _
  unfold spinVelocity boostCross
  simp only [sum3]
  exact contDiff_const.mul
    (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h x))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h y)))).add
       (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h z))))

theorem weylVariation_C1 (R : ℝ) {W : ChartField}
    (hW : ∀ i j, ContDiff ℝ 2 (fun w => W w i j)) : ChartC1 (weylVariation R W) := by
  intro i j
  have h0 (a b : Axis) : ContDiff ℝ 1 (fun w => W w a b) := (hW a b).of_le (by norm_num)
  have hs : ContDiff ℝ 1 (fun w : SpacetimeFrequency => ((-(eventCoords w).1/R : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp eventCoords.contDiff).neg.div_const _)
  have hV : ContDiff ℝ 1 (fun w => eventToChart (diamondVelocity R (eventCoords w))) :=
    variationChartCLM.contDiff.comp (((diamondVelocity_smooth R).comp eventCoords.contDiff).of_le (by simp))
  have hd : ContDiff ℝ 1 (fun w => fderiv ℝ (fun u => W u i j) w
      (eventToChart (diamondVelocity R (eventCoords w)))) :=
    ((hW i j).contDiff_fderiv_apply (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      (contDiff_id.prodMk hV)
  have h₁ (a : Axis) : ContDiff ℝ 1 (fun w => spinVelocity R (eventCoords w) i a * W w a j) :=
    ((spinVelocity_smooth R i a).of_le (by simp)).mul (h0 a j)
  have h₂ (b : Axis) : ContDiff ℝ 1 (fun w => W w i b * spinVelocity R (eventCoords w) j b) :=
    (h0 i b).mul ((spinVelocity_smooth R j b).of_le (by simp))
  exact ((contDiff_const.mul hs).mul (h0 i j)).add
    (hd.add ((((h₁ x).add (h₁ y)).add (h₁ z)).add (((h₂ x).add (h₂ y)).add (h₂ z))))

theorem weylVariation_symmetric (R : ℝ) {W : ChartField}
    (hW : ∀ w i j, W w i j = W w j i) (w : SpacetimeFrequency) (i j : Axis) :
    weylVariation R W w i j = weylVariation R W w j i := by
  have he : (fun u => W u i j) = (fun u => W u j i) := funext fun u => hW u i j
  unfold weylVariation
  rw [he, hW w i j]
  unfold fieldSpinDerivative
  simp only [sum3, hW w x j, hW w y j, hW w z j, hW w x i, hW w y i, hW w z i]
  ring

def freeSelfDual (u : CoreTensor) : ChartField := fun w =>
  selfDual (freeElectricReal u (eventCoords w).1 (eventCoords w).2)
    (freeMagneticReal u (eventCoords w).1 (eventCoords w).2)

theorem freeSelfDual_C2 (u : CoreTensor) (i j : Axis) :
    ContDiff ℝ 2 (fun w => freeSelfDual u w i j) := by
  have hce : (fun w => (freeElectricReal u (eventCoords w).1 (eventCoords w).2 i j : ℂ)) =
      fun w => Complex.ofRealCLM (Complex.reCLM (freeElectricWave u w i j)) :=
    funext fun w => congrFun (congrFun (congrFun (chartElectric_real_eq u) w) i) j
  have hcb : (fun w => (freeMagneticReal u (eventCoords w).1 (eventCoords w).2 i j : ℂ)) =
      fun w => Complex.ofRealCLM (Complex.reCLM (freeMagneticWave u w i j)) :=
    funext fun w => congrFun (congrFun (congrFun (chartMagnetic_real_eq u) w) i) j
  unfold freeSelfDual selfDual
  have HE := Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (freeElectricWave_C2 u i j))
  have HB := Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (freeMagneticWave_C2 u i j))
  change ContDiff ℝ 2 (fun w => Complex.ofRealCLM (Complex.reCLM (freeElectricWave u w i j))) at HE
  rw [← hce] at HE
  change ContDiff ℝ 2 (fun w => Complex.ofRealCLM (Complex.reCLM (freeMagneticWave u w i j))) at HB
  rw [← hcb] at HB
  exact HE.add (contDiff_const.mul HB)

def finiteWeylElectricVariation (R : ℝ) (u : CoreTensor) : Field :=
  fun t p i j => (weylVariation R (freeSelfDual u) (eventToChart (t,p)) i j).re

def finiteWeylMagneticVariation (R : ℝ) (u : CoreTensor) : Field :=
  fun t p i j => (weylVariation R (freeSelfDual u) (eventToChart (t,p)) i j).im

theorem finiteWeylElectricVariation_C1 (R : ℝ) (u : CoreTensor) :
    ContDiff ℝ 1 (Function.uncurry (finiteWeylElectricVariation R u)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.reCLM.contDiff.comp
    ((weylVariation_C1 R (freeSelfDual_C2 u) i j).comp variationChartCLM.contDiff)

theorem finiteWeylMagneticVariation_C1 (R : ℝ) (u : CoreTensor) :
    ContDiff ℝ 1 (Function.uncurry (finiteWeylMagneticVariation R u)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact Complex.imCLM.contDiff.comp
    ((weylVariation_C1 R (freeSelfDual_C2 u) i j).comp variationChartCLM.contDiff)

theorem freeSelfDual_symmetric (u : CoreTensor) (hu : TT (pack u).val)
    (w : SpacetimeFrequency) (i j : Axis) :
    freeSelfDual u w i j = freeSelfDual u w j i := by
  simp only [freeSelfDual, selfDual, freeElectricReal_symm u hu _ _ i j,
    freeMagneticReal_symm u hu _ _ i j]

theorem finiteWeylElectricVariation_symmetric (R : ℝ) (u : CoreTensor) (hu : TT (pack u).val)
    (t : ℝ) (p : Position) (i j : Axis) :
    finiteWeylElectricVariation R u t p i j = finiteWeylElectricVariation R u t p j i :=
  congrArg Complex.re (weylVariation_symmetric R (freeSelfDual_symmetric u hu) _ i j)

theorem finiteWeylMagneticVariation_symmetric (R : ℝ) (u : CoreTensor) (hu : TT (pack u).val)
    (t : ℝ) (p : Position) (i j : Axis) :
    finiteWeylMagneticVariation R u t p i j = finiteWeylMagneticVariation R u t p j i :=
  congrArg Complex.im (weylVariation_symmetric R (freeSelfDual_symmetric u hu) _ i j)


private theorem coreSpatialJet_real_of_slice {F : ChartField} (hf : ChartC1 F) (T : CoreTensor)
    (hT : ∀ q i j, (F (0,q) i j).re = coreValue q T i j)
    (q : Space) (a i j : Axis) :
    (fieldD (0,basis a) F (0,q) i j).re = coreSpatialJet q T a i j := by
  let L : Space →L[ℝ] SpacetimeFrequency := ContinuousLinearMap.inr ℝ ℝ Space
  have h := (((hf i j).differentiable (by decide)) (L q)).hasFDerivAt.comp q L.hasFDerivAt
  have hr := Complex.reCLM.hasFDerivAt.comp q h
  have he : (Complex.reCLM : ℂ → ℝ) ∘ (fun z => F z i j) ∘ L =
      (Complex.reCLM : ℂ → ℝ) ∘ ((T i j).val : Space → ℂ) :=
    funext fun z => hT z i j
  have hg := Complex.reCLM.hasFDerivAt.comp q ((T i j).val.differentiable q).hasFDerivAt
  change HasFDerivAt ((Complex.reCLM : ℂ → ℝ) ∘ (fun z => F z i j) ∘ L) _ q at hr
  rw [he] at hr
  have hs := congrArg (fun A : Space →L[ℝ] ℝ => A (basis a)) (hr.unique hg)
  simpa only [fieldD, coreSpatialJet, show (dV a (T i j)).val = partialD a (T i j).val from rfl,
    partialD, directional, SchwartzMap.pderivCLM_apply] using hs

private theorem coreCurl_real_of_slice {F : ChartField} (hf : ChartC1 F) (T : CoreTensor)
    (hT : ∀ q i j, (F (0,q) i j).re = coreValue q T i j)
    (q : Space) (i j : Axis) :
    (fieldCurl F (0,q) i j).re = curl (coreSpatialJet q T) i j := by
  cases i <;> simp [fieldCurl, curl, columnCurl, sum3, eps, Complex.add_re,
    coreSpatialJet_real_of_slice hf T hT]

private theorem chartVelocity_on_slice (R : ℝ) (p : Position) :
    eventToChart (diamondVelocity R (0,p)) = sliceLapse R p • ((1,0) : SpacetimeFrequency) := by
  have he : diamondVelocity R (0,p) = sliceLapse R p • ((1,0) : Event) := by
    simp [diamondVelocity, sliceLapse]
  change variationChartCLM (diamondVelocity R (0,p)) = _
  rw [he,map_smul]
  rfl

private theorem weylSpin_real_im (R : ℝ) (w : SpacetimeFrequency) (E B : Tensor ℝ)
    (he : ∀ i j, E i j = E j i) (hb : ∀ i j, B i j = B j i) (i j : Axis) :
    (fieldSpinDerivative R w (selfDual E B) i j).re =
        boost (sliceBoost R (eventCoords w).2) B i j ∧
      (fieldSpinDerivative R w (selfDual E B) i j).im =
        -boost (sliceBoost R (eventCoords w).2) E i j := by
  constructor <;> cases i <;> cases j <;> simp [fieldSpinDerivative, spinVelocity, boostCross,
    boost, cross, sliceBoost, sum3, eps, selfDual, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.add_im, he y x, he z x, he z y, hb y x, hb z x, hb z y] <;> ring

private theorem freeSelfDual_time_fderiv (u : CoreTensor) (w : SpacetimeFrequency) (i j : Axis) :
    fderiv ℝ (fun z => freeSelfDual u z i j) w (1,0) =
      ((fieldD (1,0) (freeElectricWave u) w i j).re : ℂ) +
        I * ((fieldD (1,0) (freeMagneticWave u) w i j).re : ℂ) := by
  have he := Complex.ofRealCLM.hasFDerivAt.comp w
    (Complex.reCLM.hasFDerivAt.comp w
      (((freeElectricWave_C1 u i j).differentiable (by decide)) w).hasFDerivAt)
  have hb := Complex.ofRealCLM.hasFDerivAt.comp w
    (Complex.reCLM.hasFDerivAt.comp w
      (((freeMagneticWave_C1 u i j).differentiable (by decide)) w).hasFDerivAt)
  have hsum := he.add (hb.const_mul I)
  have heq : (fun z => freeSelfDual u z i j) =
      (fun z => realWave (freeElectricWave u) z i j + I * realWave (freeMagneticWave u) z i j) := by
    funext z
    change realChart (freeElectricReal u) z i j + I * realChart (freeMagneticReal u) z i j = _
    rw [chartElectric_real_eq, chartMagnetic_real_eq]
  rw [heq]
  exact congrArg (fun L : SpacetimeFrequency →L[ℝ] ℂ => L (1,0)) hsum.fderiv

theorem oneParticleCoordinate_TT (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) :
    TT (pack (oneParticleCoordinate h P)).val :=
  annularTT.add_mem (TT_pack_smul _ _ (tensorPower_TT _ _ hh))
    (TT_pack_smul _ _ (tensorPower_TT _ _ hP))

/-- The geometric initial slice computed from the finite action, on the
real canonical data. The electric and magnetic curl signs are fixed by
the actual inverse-cone equations, not assumed as slice data. -/
theorem finiteWeylVariation_canonical_slice {R : ℝ} (hR : R ≠ 0)
    (h P : CoreTensor) (hh : TT (pack h).val) (hP : TT (pack P).val)
    (hre : RealTensor h) (hrp : RealTensor P) (p : Position) :
    let u := oneParticleCoordinate h P
    let q := (eventToChart (0,p)).2
    let E := coreValue q (electric h)
    let B := coreValue q (magnetic R hR P)
    let N := sliceLapse R (axisPosition q)
    let a := sliceBoost R (axisPosition q)
    finiteWeylElectricVariation R u 0 p = lieElectricSlice N a (curl (coreSpatialJet q (magnetic R hR P))) B ∧
    finiteWeylMagneticVariation R u 0 p = lieMagneticSlice N a E (fun i j => -curl (coreSpatialJet q (electric h)) i j) := by
  let u := oneParticleCoordinate h P
  let w := eventToChart (0,p)
  have hu : TT (pack u).val := oneParticleCoordinate_TT h P hh hP
  have hw : eventCoords w = (0,p) := eventCoords_eventToChart _
  have hpos : axisPosition w.2 = p := congrArg Prod.snd hw
  have hE (q : Space) (i j : Axis) : (freeElectricWave u (0,q) i j).re = coreValue q (electric h) i j := by
    have he := freeElectricReal_initial h P hrp (axisPosition q) i j
    have hq : eventToChart (0,axisPosition q) = (0,q) := eventToChart_eventCoords (0,q)
    simpa only [freeElectricReal,hq,coreValue] using he
  have hB (q : Space) (i j : Axis) : (freeMagneticWave u (0,q) i j).re = coreValue q (magnetic R hR P) i j := by
    have hb := freeMagneticReal_initial R hR h P hre (axisPosition q) i j
    have hq : eventToChart (0,axisPosition q) = (0,q) := eventToChart_eventCoords (0,q)
    simpa only [freeMagneticReal,hq,coreValue] using hb
  have hw0 : w = (0,w.2) := Prod.ext rfl rfl
  have eE : freeElectricReal u 0 p = coreValue w.2 (electric h) := by
    funext i j
    exact hE w.2 i j
  have eB : freeMagneticReal u 0 p = coreValue w.2 (magnetic R hR P) := by
    funext i j
    exact hB w.2 i j
  have hEs (i j : Axis) : coreValue w.2 (electric h) i j = coreValue w.2 (electric h) j i := by
    rw [← eE]
    exact freeElectricReal_symm u hu _ _ i j
  have hBs (i j : Axis) : coreValue w.2 (magnetic R hR P) i j = coreValue w.2 (magnetic R hR P) j i := by
    rw [← eB]
    exact freeMagneticReal_symm u hu _ _ i j
  have htime (i j : Axis) :
      fderiv ℝ (fun z => freeSelfDual u z i j) w (1,0) =
        (curl (coreSpatialJet w.2 (magnetic R hR P)) i j : ℂ) -
          I*(curl (coreSpatialJet w.2 (electric h)) i j : ℂ) := by
    rw [freeSelfDual_time_fderiv, (freeWaves_curl_system u hu w).1, (freeWaves_curl_system u hu w).2]
    simp only [Pi.neg_apply, Complex.neg_re, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
    rw [hw0, coreCurl_real_of_slice (freeMagneticWave_C1 u) _ hB,
      coreCurl_real_of_slice (freeElectricWave_C1 u) _ hE]
  have hj (i j : Axis) :
      weylVariation R (freeSelfDual u) w i j =
        sliceLapse R p •
          ((curl (coreSpatialJet w.2 (magnetic R hR P)) i j : ℂ) -
            I*(curl (coreSpatialJet w.2 (electric h)) i j : ℂ)) +
          fieldSpinDerivative R w (selfDual (coreValue w.2 (electric h))
            (coreValue w.2 (magnetic R hR P))) i j := by
    unfold weylVariation
    have hscale : -(eventCoords w).1/R = 0 := by rw [hw]; simp
    have hspin : freeSelfDual u w =
        selfDual (coreValue w.2 (electric h)) (coreValue w.2 (magnetic R hR P)) := by
      unfold freeSelfDual
      rw [hw,eE,eB]
    rw [hscale, Complex.ofReal_zero, mul_zero, zero_mul, zero_add, hw, chartVelocity_on_slice,
      map_smul, htime, hspin]
  constructor <;> funext i j
  · change (weylVariation R (freeSelfDual u) w i j).re =
      lieElectricSlice (sliceLapse R (axisPosition w.2)) (sliceBoost R (axisPosition w.2))
        (curl (coreSpatialJet w.2 (magnetic R hR P))) (coreValue w.2 (magnetic R hR P)) i j
    rw [lieElectricSlice_formula, hpos, hj]
    simp [weylSpin_real_im R w _ _ hEs hBs i j, hw, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.sub_re, Complex.real_smul]
  · change (weylVariation R (freeSelfDual u) w i j).im =
      lieMagneticSlice (sliceLapse R (axisPosition w.2)) (sliceBoost R (axisPosition w.2))
        (coreValue w.2 (electric h)) (fun i j => -curl (coreSpatialJet w.2 (electric h)) i j) i j
    rw [lieMagneticSlice_formula _ _ _ _ hEs, hpos, hj]
    simp [weylSpin_real_im R w _ _ hEs hBs i j, hw, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.real_smul, sub_eq_add_neg]

/-- A concrete inhabitant of the comparison structure on real TT phase
space. In particular, it supplies both C¹ fields and their initial data. -/
def physicalVariation_of_finiteWeyl {R : ℝ} (hR : R ≠ 0)
    (h P : CoreTensor) (hh : TT (pack h).val) (hP : TT (pack P).val)
    (hre : RealTensor h) (hrp : RealTensor P) :
    PhysicalVariation R hR (oneParticleCoordinate h P) :=
  let u := oneParticleCoordinate h P
  let hu := oneParticleCoordinate_TT h P hh hP
  PhysicalVariation.ofCanonicalSlice R hR h P hh hP hre hrp
    (finiteWeylElectricVariation R u) (finiteWeylMagneticVariation R u)
    (finiteWeylElectricVariation_C1 R u) (finiteWeylMagneticVariation_C1 R u)
    (finiteWeylElectricVariation_symmetric R u hu) (finiteWeylMagneticVariation_symmetric R u hu)
    (fun q i j => by
      have hq : eventToChart (0,axisPosition q) = (0,q) := eventToChart_eventCoords (0,q)
      have he (i j : Axis) : freeElectricReal u 0 (axisPosition q) i j = coreValue q (electric h) i j := by
        simpa only [hq,coreValue] using freeElectricReal_initial h P hrp (axisPosition q) i j
      calc
        _ = freeElectricReal u 0 (axisPosition q) i j := (he i j).symm
        _ = freeElectricReal u 0 (axisPosition q) j i := freeElectricReal_symm u hu _ _ i j
        _ = _ := he j i)
    (fun p _ => finiteWeylVariation_canonical_slice hR h P hh hP hre hrp p)

#print axioms physicalVariation_of_finiteWeyl

end Graviton.SchwartzFourier
