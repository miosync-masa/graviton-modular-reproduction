import ConformalVariation
import OneParticleCore

/-! The canonical Schwartz-core velocity has the geometric conformal
slice coefficients, evaluated in the Cartesian coordinates. -/
noncomputable section

open Graviton.Axis Complex
open scoped SchwartzMap

namespace Graviton.ConformalCoreSlice

open ConformalVariation CurvatureEnergy LocalEnergy SchwartzFourier

def axisPosition (p : Space) : Position := fun i => p (index i)

def coreValue (p : Space) (T : CoreTensor) : Tensor ℝ :=
  fun i j => ((T i j).val p).re

def coreSpatialJet (p : Space) (T : CoreTensor) : SpatialJet :=
  fun a i j => ((dV a (T i j)).val p).re

private theorem real_lapse (R : ℝ) (hR : R ≠ 0) (p : Space) (f : V) :
    ((nV R f).val p).re = sliceLapse R (axisPosition p) * (f.val p).re := by
  change (lapseMul R f.val p).re = _
  simp only [lapseMul, quadSum, SchwartzMap.add_apply, SchwartzMap.smul_apply, smul_eq_mul,
    coordMul_apply, coordCLM_apply]
  rw [show (R : ℂ) / 2 = ((R / 2 : ℝ) : ℂ) by push_cast; rfl,
    show -(1 / (2 * (R : ℂ))) = ((-(1 / (2 * R)) : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, sliceLapse, axisPosition, sqLength, sum3]
  field_simp [hR]
  ring

private theorem real_boost (R : ℝ) (p : Space) (a : Axis) (f : V) :
    ((aV R a f).val p).re = sliceBoost R (axisPosition p) a * (f.val p).re := by
  change ((-(1 / (R : ℂ)) • coordMul a f.val) p).re = _
  rw [show -(1 / (R : ℂ)) = ((-(1 / R) : ℝ) : ℂ) by push_cast; rfl]
  simp only [SchwartzMap.smul_apply, smul_eq_mul, coordMul_apply, coordCLM_apply,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    sliceBoost, axisPosition]
  ring

/-- The actual canonical curvature RHS has exactly the coefficients of
the geometric slice formula, with the unsymmetrized curl on TT data. -/
theorem real_curvatureRhs (R : ℝ) (hR : R ≠ 0) (p : Space) (T : CoreTensor) (i j : Axis) :
    coreValue p (curvatureRhs R hR T) i j =
      sliceLapse R (axisPosition p) * curl (coreSpatialJet p T) i j +
      boost (sliceBoost R (axisPosition p)) (coreValue p T) i j := by
  have hc (i j : Axis) : (((ballOps R hR).curl T i j).val p).re =
      curl (coreSpatialJet p T) i j := by
    cases i <;>
      simp [Graviton51.Ops.curl, ballOps, curl, coreSpatialJet, columnCurl, sum3, eps,
        sub_eq_add_neg]; ring
  have ha (i j : Axis) : (((ballOps R hR).across T i j).val p).re =
      cross (sliceBoost R (axisPosition p)) (fun k => coreValue p T k j) i := by
    cases i <;>
      simp [Graviton51.Ops.across, ballOps, cross, coreValue, sum3, eps,
        real_boost, sub_eq_add_neg]; ring
  simp only [coreValue, curvatureRhs, Submodule.coe_add, SchwartzMap.add_apply, Complex.add_re,
    real_lapse R hR, hc, ha, boost]

/-- The corrected Hamiltonian velocity supplies the two geometric
curvature slice RHSs, and is the same velocity as -i k_R u in the
one-particle coordinate. -/
theorem canonical_velocity_and_slice (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) (p : Space) :
    oneParticleCoordinate (correctedHdot R P) (momentumDot R hR h) =
      (-I) • kCore R hR (oneParticleCoordinate h P) ∧
    (∀ i j, coreValue p (electric (correctedHdot R P)) i j =
      sliceLapse R (axisPosition p) * curl (coreSpatialJet p (magnetic R hR P)) i j +
        boost (sliceBoost R (axisPosition p)) (coreValue p (magnetic R hR P)) i j) ∧
    (∀ i j, coreValue p (magnetic R hR (momentumDot R hR h)) i j =
      -sliceLapse R (axisPosition p) * curl (coreSpatialJet p (electric h)) i j -
        boost (sliceBoost R (axisPosition p)) (coreValue p (electric h)) i j) := by
  obtain ⟨he,hb⟩ := corrected_hamiltonian_weyl_flow R hR h P hh hP
  refine ⟨oneParticle_velocity R hR h P hh hP, ?_, ?_⟩
  · rw [he]
    exact real_curvatureRhs R hR p _
  · intro i j
    rw [hb]
    have ha := real_curvatureRhs R hR p (electric h) i j
    change -coreValue p (curvatureRhs R hR (electric h)) i j = _
    rw [ha]
    ring

#print axioms real_curvatureRhs
#print axioms canonical_velocity_and_slice


/-- The geometric slice and the canonical slice agree on the concrete
Schwartz data. This uses the unsymmetrized free curl, as in the paper's
TT free equation. -/
theorem canonical_lie_slice (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val) (p : Space)
    (hEs : ∀ i j, coreValue p (electric h) i j = coreValue p (electric h) j i) :
    let E := coreValue p (electric h)
    let B := coreValue p (magnetic R hR P)
    let N := sliceLapse R (axisPosition p)
    let a := sliceBoost R (axisPosition p)
    oneParticleCoordinate (correctedHdot R P) (momentumDot R hR h) =
      (-I) • kCore R hR (oneParticleCoordinate h P) ∧
    lieElectricSlice N a (curl (coreSpatialJet p (magnetic R hR P))) B =
      coreValue p (electric (correctedHdot R P)) ∧
    lieMagneticSlice N a E (fun i j => -curl (coreSpatialJet p (electric h)) i j) =
      coreValue p (magnetic R hR (momentumDot R hR h)) := by
  obtain ⟨hu, he, hb⟩ := canonical_velocity_and_slice R hR h P hh hP p
  refine ⟨hu, ?_, ?_⟩
  · funext i j
    rw [lieElectricSlice_formula, he]
  · funext i j
    rw [lieMagneticSlice_formula _ _ _ _ hEs, hb]
    ring

#print axioms canonical_lie_slice

end Graviton.ConformalCoreSlice
