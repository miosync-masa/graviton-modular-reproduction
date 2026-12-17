import FreeFieldEvolution
import FreeFieldInitial
import PhysicalFourierSpace

/-! Local generator comparison in the realized Fourier Hilbert space.
The geometric test flow and its differential are explicit inputs. -/

noncomputable section

open scoped SchwartzMap ContDiff ComplexConjugate
open Set Complex Graviton.Axis
open Graviton.CurvaturePairing Graviton.CurvatureEnergy Graviton.ConformalVariation
open Graviton.ConformalCoreSlice Graviton.LocalEnergy

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

/-- A conformal variation compared with the concrete free evolution of
its canonical velocity. The slice is stated on real Cauchy curvature
data, not as an equality of local spacetime smears. -/
structure PhysicalVariation (R : ℝ) (hR : R ≠ 0) (u : CoreTensor) where
  VE : Field
  VB : Field
  cVE : ContDiff ℝ 1 (Function.uncurry VE)
  cVB : ContDiff ℝ 1 (Function.uncurry VB)
  symVE : ∀ t p i j, VE t p i j = VE t p j i
  symVB : ∀ t p i j, VB t p i j = VB t p j i
  hDot : CoreTensor
  pDot : CoreTensor
  realHDot : RealTensor hDot
  realPDot : RealTensor pDot
  velocity : oneParticleCoordinate hDot pDot = (-I) • kCore R hR u
  slice : ∀ p, Real.sqrt (sqLength p) < R →
    VE 0 p = coreValue (eventToChart (0,p)).2 (electric hDot) ∧
    VB 0 p = coreValue (eventToChart (0,p)).2 (magnetic R hR pDot)

private theorem real_tensor_scale (c : ℝ) (T : CoreTensor) (h : RealTensor T) :
    RealTensor ((c : ℂ) • T) := by
  intro i j p
  change conj ((c : ℂ) * (T i j).val p) = _
  rw [map_mul, Complex.conj_ofReal, h i j p]
  rfl

private theorem real_tensor_sub (T U : CoreTensor) (hT : RealTensor T) (hU : RealTensor U) :
    RealTensor (T - U) := by
  intro i j p
  change conj ((T i j).val p - (U i j).val p) = _
  rw [map_sub, hT i j p, hU i j p]
  rfl

private theorem real_correctedHdot (R : ℝ) (hR : R ≠ 0) (P : CoreTensor) (hP : RealTensor P) :
    RealTensor (correctedHdot R P) := by
  unfold correctedHdot einsteinHdot
  apply real_tensor_sub
  · apply real_tensor_scale (2 : ℝ)
    apply ballProjector_real
    intro i j p
    change conj (lapseMul R (P i j).val p) = lapseMul R (P i j).val p
    rw [lapseMul_radial R hR]
    simp [map_mul, hP i j p, map_ofNat]
  · apply real_tensor_scale (2 : ℝ)
    have hd (f : V) : dPower (-2) f = inverseNegativeLap f := by
      apply negativeLapV_injective
      rw [negativeLapV_inverse, ← dPower_two, dPower_add_exponent]
      norm_num
      exact dPower_zero f
    intro i j p
    change conj ((1 / (R : ℂ)) * (inverseNegativeLap (P i j)).val p) = _
    simp [cV, ← hd, dPower_real (-2) _ (hP i j) p]

private theorem real_momentumDot (R : ℝ) (hR : R ≠ 0) (h : CoreTensor) (hh : RealTensor h) :
    RealTensor (momentumDot R hR h) := by
  unfold momentumDot
  have hc : ((-(1/2 : ℝ) : ℝ) : ℂ) = -(1/2 : ℂ) := by push_cast; rfl
  rw [← hc]
  exact real_tensor_scale (-(1/2 : ℝ)) _ (ballProjector_real _
    (fun i j => metricLin_real R hR (h i j) (hh i j)))

/-- The geometric slice from the canonical fields is precisely the
Cauchy data expected by the free comparison. -/
def PhysicalVariation.ofCanonicalSlice (R : ℝ) (hR : R ≠ 0) (h P : CoreTensor)
    (hh : TT (pack h).val) (hP : TT (pack P).val)
    (hre : RealTensor h) (hrp : RealTensor P) (VE VB : Field)
    (cVE : ContDiff ℝ 1 (Function.uncurry VE)) (cVB : ContDiff ℝ 1 (Function.uncurry VB))
    (symVE : ∀ t p i j, VE t p i j = VE t p j i)
    (symVB : ∀ t p i j, VB t p i j = VB t p j i)
    (hEs : ∀ p i j, coreValue p (electric h) i j = coreValue p (electric h) j i)
    (hslice : ∀ p, Real.sqrt (sqLength p) < R →
      let q := (eventToChart (0,p)).2
      let E := coreValue q (electric h)
      let B := coreValue q (magnetic R hR P)
      let N := sliceLapse R (axisPosition q)
      let a := sliceBoost R (axisPosition q)
      VE 0 p = lieElectricSlice N a (curl (coreSpatialJet q (magnetic R hR P))) B ∧
      VB 0 p = lieMagneticSlice N a E (fun i j => -curl (coreSpatialJet q (electric h)) i j)) :
    PhysicalVariation R hR (oneParticleCoordinate h P) where
  VE := VE
  VB := VB
  cVE := cVE
  cVB := cVB
  symVE := symVE
  symVB := symVB
  hDot := correctedHdot R P
  pDot := momentumDot R hR h
  realHDot := real_correctedHdot R hR P hrp
  realPDot := real_momentumDot R hR h hre
  velocity := oneParticle_velocity R hR h P hh hP
  slice := by
    intro p hp
    let q := (eventToChart (0,p)).2
    obtain ⟨_,he,hb⟩ := canonical_lie_slice R hR h P hh hP q (hEs q)
    obtain ⟨hve,hvb⟩ := hslice p hp
    exact ⟨hve.trans he, hvb.trans hb⟩

def PhysicalVariation.toComparison {R : ℝ} {hR : R ≠ 0} {u : CoreTensor}
    (F : PhysicalVariation R hR u) (hu : TT (pack u).val) :
    ComparisonFields R where
  E := freeElectricReal u
  B := freeMagneticReal u
  VE := F.VE
  VB := F.VB
  FE := freeElectricReal ((-I) • kCore R hR u)
  FB := freeMagneticReal ((-I) • kCore R hR u)
  cVE := F.cVE
  cVB := F.cVB
  cFE := freeElectricReal_C1 _
  cFB := freeMagneticReal_C1 _
  symVE := F.symVE
  symVB := F.symVB
  freeSystem := fun _ hq => freeReal_system_in_diamond _
    (TT_pack_smul _ _ (kCore_TT R hR u hu)) hq
  slice := by
    intro p hp
    obtain ⟨he,hb⟩ := F.slice p hp
    refine ⟨?_,?_⟩ <;> rw [← F.velocity]
    · rw [he]
      funext i j
      exact (freeElectricReal_initial _ _ F.realPDot _ i j).symm
    · rw [hb]
      funext i j
      exact (freeMagneticReal_initial R hR _ _ F.realHDot _ i j).symm

/-- The test-flow obligations now imply the formal-adjoint pairing in
an isometric realization (in particular, using `physicalFourierEmbed`).
Neither the free PDE nor its initial value
nor either smearing inner product is assumed in this theorem. -/
theorem physical_local_generator_pairing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R : ℝ) (hR : R ≠ 0) (S A : H →ₗ.[ℂ] H)
    (embed : H →ₗᵢ[ℂ] FourierTensorL2)
    (v : LocalTestPair (chartDiamond R) → S.domain)
    (hv : ∀ φ, embed (v φ : H) = φ.vector)
    (hspan : Submodule.span ℂ (v '' {φ | φ.IsReal}) = ⊤)
    (T : ℝ → LocalTestPair (chartDiamond R) → LocalTestPair (chartDiamond R))
    (dT : LocalTestPair (chartDiamond R) → LocalTestPair (chartDiamond R))
    (U : ℝ → H →ₗ[ℂ] H)
    (hcov : ∀ s φ, (v (T s φ) : H) = U s (v φ : H))
    (hgen : ∀ φ, HasDerivAt (fun s => U s (v φ : H)) (I • S (v φ)) 0)
    (hdiff : ∀ φ, HasDerivAt (fun s => (v (T s φ) : H))
      (v (dT φ) : H) 0)
    (hReal : ∀ φ, φ.IsReal → (dT φ).IsReal)
    (data : A.domain → CoreTensor)
    (hTT : ∀ u, TT (pack (data u)).val)
    (hData : ∀ u : A.domain, embed (u : H) =
      coreFourierL2 (data u))
    (hOp : ∀ u, embed (A u) = coreFourierL2 (kCore R hR (data u)))
    (F : ∀ u, PhysicalVariation R hR (data u))
    (hDual : ∀ φ u, φ.IsReal →
      chartSmear φ.e φ.b (realChart (F u).VE) (realChart (F u).VB) =
      chartSmear (dT φ).e (dT φ).b (realChart (freeElectricReal (data u)))
        (realChart (freeMagneticReal (data u)))) :
    S.IsFormalAdjoint A := by
  refine local_generator_pairing R S A embed v hv hspan T dT U hcov hgen hdiff
    (fun u => (F u).toComparison (hTT u)) hReal ?_ ?_ hDual
  · intro φ u hφ
    rw [← embed.inner_map_map (v φ : H) (u : H)]
    change (chartSmear φ.e φ.b (realChart (freeElectricReal (data u)))
      (realChart (freeMagneticReal (data u)))).re =
      (inner ℂ (embed (v φ : H))
        (embed (u : H))).re
    rw [hv, hData]
    exact localTest_real_pairing φ hφ.1 hφ.2 _ (hTT u)
  · intro φ u hφ
    rw [← embed.inner_map_map (v φ : H) ((-I) • A u)]
    change (chartSmear φ.e φ.b (realChart (freeElectricReal ((-I) • kCore R hR (data u))))
      (realChart (freeMagneticReal ((-I) • kCore R hR (data u))))).re =
      (inner ℂ (embed (v φ : H))
        (embed ((-I) • A u))).re
    rw [hv, map_smul, hOp]
    exact localTest_velocity_pairing φ hφ.1 hφ.2 R hR _ (hTT u)

#print axioms PhysicalVariation.ofCanonicalSlice
#print axioms PhysicalVariation.toComparison
#print axioms physical_local_generator_pairing

end Graviton.SchwartzFourier
