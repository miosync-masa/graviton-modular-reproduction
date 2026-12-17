import FreeFieldPairing
import OneParticleReality

/-! Fourier inversion at the initial slice, with both canonical
curvature fields and the magnetic Fourier sign fixed. -/

noncomputable section

open scoped SchwartzMap ContDiff ComplexConjugate RealInnerProductSpace FourierTransform
open MeasureTheory Filter Set Complex Graviton.Axis
open Graviton.CurvaturePairing

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

theorem inverseConeWave_ft_at_zero (f : SMap) (q : Space) :
    inverseConeWave (ft f) (0,q) = f q := by
  calc
    inverseConeWave (ft f) (0,q) = 𝓕⁻ (𝓕 (f : Space → ℂ)) q := by
      rw [Real.fourierIntegralInv_eq']
      apply integral_congr_ae
      filter_upwards with ξ
      change inverseConePhase ξ (0,q) * ft f ξ =
        exp (((2 * Real.pi * inner ℝ ξ q : ℝ) : ℂ) * I) * Real.fourierIntegral f ξ
      rw [show ft f ξ = Real.fourierIntegral f ξ from rfl]
      congr 1
      simp [inverseConePhase, temporalPhase, spatialPhase, ← Complex.exp_conj, real_inner_comm,
        map_ofNat]
    _ = f q := f.integrable.fourier_inversion (ft f).integrable f.continuous.continuousAt

private theorem power_on_coordinate (a : ℝ) (h P : CoreTensor) :
    tensorPower a (oneParticleCoordinate h P) =
      (1 / 2 : ℂ) • tensorPower (a + 1/2) h + I • tensorPower (a + -1/2) P := by
  change tensorPowerLinear a (_ + _) = _
  rw [map_add, map_smul, map_smul]
  change (1 / 2 : ℂ) • tensorPower a (tensorPower (1/2) h) +
    I • tensorPower a (tensorPower (-1/2) P) = _
  simp only [tensorPower_composition]

private theorem electric_amplitude_ft (u : CoreTensor) (ξ : Space) (i j : Axis) :
    freeElectricAmplitude u ξ i j = ft (tensorPower (3/2) u i j).val ξ := by
  exact (ft_dPower (3/2) (u i j) ξ).symm

private theorem electric_initial_complex (h P : CoreTensor) (q : Space) (i j : Axis) :
    freeElectricWave (oneParticleCoordinate h P) (0,q) i j =
      (electric h i j).val q + I * (tensorPower 1 P i j).val q := by
  unfold freeElectricWave
  simp_rw [electric_amplitude_ft]
  rw [inverseConeWave_ft_at_zero, power_on_coordinate, show (3/2 : ℝ) + 1/2 = 2 by norm_num,
    show (3/2 : ℝ) + -1/2 = 1 by norm_num]
  change (1/2 : ℂ) * (dPower 2 (h i j)).val q + I * (tensorPower 1 P i j).val q = _
  rw [dPower_two]
  rfl

theorem freeElectricReal_initial (h P : CoreTensor) (hP : RealTensor P)
    (p : Graviton.CurvatureEnergy.Position) (i j : Axis) :
    freeElectricReal (oneParticleCoordinate h P) 0 p i j =
      ((electric h i j).val (eventToChart (0,p)).2).re := by
  let q := (eventToChart (0,p)).2
  change (freeElectricWave (oneParticleCoordinate h P) (0,q) i j).re = _
  rw [electric_initial_complex]
  have hz := Complex.conj_eq_iff_im.mp (tensorPower_real 1 P hP i j q)
  simp [Complex.add_re, Complex.mul_re, hz, q]

#print axioms freeElectricReal_initial


private theorem ft_magnetic (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) (ξ : Space) (i j : Axis) :
    ft (magnetic R hR T i j).val ξ =
      frequencyScale ξ * angularRotation (unitDirection ξ) (fun a b => ft (T a b).val ξ) i j := by
  have hsymbol (a : Axis) : symbol (basis a) ξ = frequencyScale ξ * unitDirection ξ a := by
    by_cases hξ : ξ = 0
    · subst ξ
      simp [symbol, frequencyScale]
    · exact normalized_symbol ξ hξ a
  cases i <;> simp only [magnetic, Graviton51.Ops.curl, ballOps, Submodule.coe_sub, map_sub,
    SchwartzMap.sub_apply, ft_dV, hsymbol, angularRotation_apply, sum3, eps] <;> ring

private theorem magnetic_amplitude_ft (R : ℝ) (hR : R ≠ 0) (u : CoreTensor)
    (ξ : Space) (i j : Axis) :
    freeMagneticAmplitude u ξ i j =
      ft (((-I) • magnetic R hR (tensorPower (1/2) u)) i j).val ξ := by
  simp only [freeMagneticAmplitude, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, map_smul,
    SchwartzMap.smul_apply, ft_magnetic]
  have hlin : (fun a b => ft (tensorPower (1/2) u a b).val ξ) =
      powerSymbol (1/2) ξ • (fun a b => ft (u a b).val ξ) := by
    funext a b
    exact ft_dPower (1/2) (u a b) ξ
  rw [hlin, map_smul]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [frequencyScale, powerSymbol, kNorm, Real.zero_rpow (show (3/2 : ℝ) ≠ 0 by norm_num)]
  have hk : 0 ≤ kNorm ξ := by unfold kNorm; positivity
  have hh : powerSymbol (3/2) ξ = (kNorm ξ : ℂ) * powerSymbol (1/2) ξ := by
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, powerSymbol, Real.rpow_add
      (show 0 < kNorm ξ by unfold kNorm; positivity), Real.rpow_one, Complex.ofReal_mul]
    rfl
  have hs : frequencyScale ξ = (kNorm ξ : ℂ) * I := by
    unfold frequencyScale kNorm
    push_cast
    ring
  rw [hh, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]

private theorem magnetic_map_add (R : ℝ) (hR : R ≠ 0) (T U : CoreTensor) :
    magnetic R hR (T + U) = magnetic R hR T + magnetic R hR U := by
  funext i j
  cases i <;>
    simp only [magnetic, Graviton51.Ops.curl, Pi.add_apply, (ballOps R hR).d_add] <;> abel

private theorem magnetic_map_smul (R : ℝ) (hR : R ≠ 0) (c : ℂ) (T : CoreTensor) :
    magnetic R hR (c • T) = c • magnetic R hR T := by
  have hd (a : Axis) (f : V) : dV a (c • f) = c • dV a f :=
    Subtype.ext (map_smul (partialD a) c f.val)
  funext i j
  cases i <;> simp only [magnetic, Graviton51.Ops.curl, ballOps, Pi.smul_apply, hd, smul_sub]

private theorem magnetic_real (R : ℝ) (hR : R ≠ 0) (T : CoreTensor) (hT : RealTensor T) :
    RealTensor (magnetic R hR T) := by
  have hd (a : Axis) (f : V) (hf : RealSchwartz f.val) : RealSchwartz (dV a f).val := by
    intro q
    have hc : ((conjCLE : ℂ →L[ℝ] ℂ) ∘ (f.val : Space → ℂ)) = f.val := funext hf
    have hj := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q (f.val.differentiable q).hasFDerivAt
    rw [hc] at hj
    exact (congrArg (fun A : Space →L[ℝ] ℂ => A (basis a)) hj.fderiv).symm
  intro i j q
  cases i <;> simp only [magnetic, Graviton51.Ops.curl, ballOps, Submodule.coe_sub,
    SchwartzMap.sub_apply, map_sub, hd _ _ (hT _ _) q]

private theorem magnetic_initial_complex (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (q : Space) (i j : Axis) :
    freeMagneticWave (oneParticleCoordinate h P) (0,q) i j =
      (magnetic R hR P i j).val q - I * ((1/2 : ℂ) * (magnetic R hR (tensorPower 1 h) i j).val q) := by
  unfold freeMagneticWave
  simp_rw [magnetic_amplitude_ft R hR]
  rw [inverseConeWave_ft_at_zero, power_on_coordinate, show (1/2 : ℝ) + 1/2 = 1 by norm_num,
    show (1/2 : ℝ) + -1/2 = 0 by norm_num, tensorPower_zero, magnetic_map_add,
    magnetic_map_smul, magnetic_map_smul]
  change -I * ((1/2 : ℂ) * (magnetic R hR (tensorPower 1 h) i j).val q +
    I * (magnetic R hR P i j).val q) = _
  rw [mul_add, ← mul_assoc (-I) I, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_mul]
  ring

theorem freeMagneticReal_initial (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor) (hh : RealTensor h)
    (p : Graviton.CurvatureEnergy.Position) (i j : Axis) :
    freeMagneticReal (oneParticleCoordinate h P) 0 p i j =
      ((magnetic R hR P i j).val (eventToChart (0,p)).2).re := by
  let q := (eventToChart (0,p)).2
  change (freeMagneticWave (oneParticleCoordinate h P) (0,q) i j).re = _
  rw [magnetic_initial_complex R hR]
  have hz := Complex.conj_eq_iff_im.mp (magnetic_real R hR _ (tensorPower_real 1 h hh) i j q)
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, hz, q]

#print axioms freeMagneticReal_initial

end Graviton.SchwartzFourier
