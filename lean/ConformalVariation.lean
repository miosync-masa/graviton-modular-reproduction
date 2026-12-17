import CurvatureIntegral
import LocalPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The Lie-derivative slice calculation and the local comparison of a
conformal variation with a free curvature evolution. -/

noncomputable section

open Graviton.Axis Complex Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Graviton.ConformalVariation

open LocalEnergy CurvatureEnergy CurvatureIntegral

local instance : Fintype Axis := Fintype.ofEquiv (Fin 3) axisFin.symm

abbrev Event := ℝ × Position

def diamond (R : ℝ) : Set Event :=
  {q | |q.1| + Real.sqrt (sqLength q.2) < R}

theorem isOpen_diamond (R : ℝ) : IsOpen (diamond R) := by
  have hs : Continuous (fun q : Event => sqLength q.2) := by
    simp only [sqLength, sum3]
    fun_prop
  exact isOpen_lt (continuous_fst.abs.add hs.sqrt) continuous_const

/-- The mixed and purely spatial covariant Weyl components in the
electric/magnetic convention of the paper. -/
def mixed (B : Tensor ℝ) (j a b : Axis) : ℝ :=
  -sum3 (fun l => eps a b l * B l j)

def spatial (E : Tensor ℝ) (k j a b : Axis) : ℝ :=
  -sum3 (fun m => sum3 (fun n => eps k j m * eps a b n * E m n))

def boost (a : Vec ℝ) (T : Tensor ℝ) (i j : Axis) : ℝ :=
  cross a (fun k => T k j) i + cross a (fun k => T k i) j

/-- At t=0 only the time transport and the boost terms of the
conformal Lie derivative contribute; its scalar conformal weight is zero. -/
def lieElectricSlice (N : ℝ) (a : Vec ℝ) (dE B : Tensor ℝ) : Tensor ℝ :=
  fun i j => N * dE i j + sum3 (fun k => a k * (mixed B j k i + mixed B i k j))

def lieMagneticSlice (N : ℝ) (a : Vec ℝ) (E dB : Tensor ℝ) : Tensor ℝ :=
  fun i j => N * dB i j - (1/2 : ℝ) * sum3 (fun p => sum3 (fun q => eps i p q *
    (sum3 (fun k => a k * spatial E k j p q) + a p * E j q - a q * E j p)))

theorem lieElectricSlice_formula (N : ℝ) (a : Vec ℝ) (dE B : Tensor ℝ) (i j : Axis) :
    lieElectricSlice N a dE B i j = N * dE i j + boost a B i j := by
  cases i <;> cases j <;> simp only [lieElectricSlice, boost, mixed, cross, eps, sum3] <;> ring

set_option maxHeartbeats 1200000 in
theorem lieMagneticSlice_formula (N : ℝ) (a : Vec ℝ) (E dB : Tensor ℝ)
    (hE : ∀ i j, E i j = E j i) (i j : Axis) :
    lieMagneticSlice N a E dB i j = N * dB i j - boost a E i j := by
  cases i <;> cases j <;>
    simp only [lieMagneticSlice, spatial, boost, cross, eps, sum3, hE y x, hE z x, hE z y] <;> ring

/-- The actual initial lapse and boost coefficient from the diamond
conformal vector field. The field comparison uses these same coefficients
on both sides. -/
def sliceLapse (R : ℝ) (p : Position) : ℝ := (R^2 - sqLength p) / (2*R)
def sliceBoost (R : ℝ) (p : Position) : Vec ℝ := fun i => -p i / R

def sliceElectricRhs (R : ℝ) (B : CurvatureEnergy.Field) (p : Position)
    (dB : SpatialJet) : Tensor ℝ :=
  fun i j => sliceLapse R p * symmetricPart (curl dB) i j + boost (sliceBoost R p) (B 0 p) i j

def sliceMagneticRhs (R : ℝ) (E : CurvatureEnergy.Field) (p : Position)
    (dE : SpatialJet) : Tensor ℝ :=
  fun i j => -sliceLapse R p * symmetricPart (curl dE) i j - boost (sliceBoost R p) (E 0 p) i j

/-- Substitute the free symmetric E/B equations into the slice of the
geometric action. The TT free equation is a special case. -/
theorem conformal_slice_from_system {E B : CurvatureEnergy.Field} {p : Position}
    (h : SymmetricSystemAt E B 0 p) (R : ℝ) :
    lieElectricSlice (sliceLapse R p) (sliceBoost R p)
      (symmetricPart (curl h.dB)) (B 0 p) = sliceElectricRhs R B p h.dB ∧
    lieMagneticSlice (sliceLapse R p) (sliceBoost R p)
      (E 0 p) (fun i j => -symmetricPart (curl h.dE) i j) = sliceMagneticRhs R E p h.dE := by
  constructor
  · funext i j
    exact lieElectricSlice_formula _ _ _ _ i j
  · funext i j
    rw [lieMagneticSlice_formula _ _ _ _ h.symmE]
    unfold sliceMagneticRhs
    ring

#print axioms lieMagneticSlice_formula
#print axioms conformal_slice_from_system


/-- Derivatives of the ambient C¹ tensor field along the coordinate
directions. -/
def timeJet (E : CurvatureEnergy.Field) (q : Event) : Tensor ℝ :=
  fun i j => deriv (fun s => E s q.2 i j) q.1

def spaceJet (E : CurvatureEnergy.Field) (q : Event) : SpatialJet :=
  fun a i j => deriv (fun s : ℝ => E q.1 (q.2 + s • axisUnit a) i j) 0

def electricResidual (E B : CurvatureEnergy.Field) (q : Event) : Tensor ℝ :=
  fun i j => timeJet E q i j - symmetricPart (curl (spaceJet B q)) i j

def magneticResidual (E B : CurvatureEnergy.Field) (q : Event) : Tensor ℝ :=
  fun i j => timeJet B q i j + symmetricPart (curl (spaceJet E q)) i j

private theorem c1_component {E : CurvatureEnergy.Field} (h : ContDiff ℝ 1 (Function.uncurry E))
    (i j : Axis) : ContDiff ℝ 1 (fun q : Event => E q.1 q.2 i j) :=
  (contDiff_pi.mp ((contDiff_pi.mp h) i)) j

private theorem time_jet_hasDerivAt {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (q : Event) (i j : Axis) :
    HasDerivAt (fun s => E s q.2 i j) (timeJet E q i j) q.1 := by
  have ht : ContDiff ℝ 1 (fun s : ℝ => (s,q.2)) := contDiff_id.prodMk contDiff_const
  exact ((c1_component h i j).comp ht).differentiable (by decide) q.1 |>.hasDerivAt

private theorem space_jet_hasDerivAt {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (q : Event) (a i j : Axis) :
    HasDerivAt (fun s : ℝ => E q.1 (q.2 + s • axisUnit a) i j)
      (spaceJet E q a i j) (0 : ℝ) := by
  have ht : ContDiff ℝ 1 (fun s : ℝ => (q.1,q.2 + s • axisUnit a)) :=
    contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
  exact ((c1_component h i j).comp ht).differentiable (by decide) 0 |>.hasDerivAt

private def coordJet (E : CurvatureEnergy.Field) (d q : Event) (i j : Axis) : ℝ :=
  fderiv ℝ (fun v : Event => E v.1 v.2 i j) q d

private theorem coordJet_eq_time {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (q : Event) (i j : Axis) :
    coordJet E (1,0) q i j = timeJet E q i j := by
  have ha : HasDerivAt (fun s : ℝ => (s,q.2)) (1,0) q.1 := (hasDerivAt_id q.1).prodMk
    (hasDerivAt_const q.1 q.2)
  have hh := ((c1_component h i j).differentiable (by decide) q).hasFDerivAt
  exact (hh.comp_hasDerivAt_of_eq q.1 ha (by cases q; rfl)).deriv.symm

private theorem coordJet_eq_space {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (q : Event) (a i j : Axis) :
    coordJet E (0,axisUnit a) q i j = spaceJet E q a i j := by
  have ha : HasDerivAt (fun s : ℝ => (q.1,q.2 + s • axisUnit a)) (0,axisUnit a) 0 :=
    by simpa using (hasDerivAt_const (0 : ℝ) q.1).prodMk (((hasDerivAt_id (0 : ℝ)).smul_const (axisUnit a)).const_add q.2)
  have hh := ((c1_component h i j).differentiable (by decide) q).hasFDerivAt
  exact (hh.comp_hasDerivAt_of_eq (0 : ℝ) ha (by cases q; simp)).deriv.symm

private theorem continuous_coordJet {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (d : Event) (i j : Axis) :
    Continuous (fun q => coordJet E d q i j) :=
  ((c1_component h i j).continuous_fderiv le_rfl).clm_apply continuous_const

private theorem continuous_sum3 {f : Axis → Event → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun q => sum3 (fun i => f i q)) :=
  ((hf x).add (hf y)).add (hf z)

private theorem continuous_symCurl {E : CurvatureEnergy.Field}
    (h : ContDiff ℝ 1 (Function.uncurry E)) (i j : Axis) :
    Continuous (fun q => symmetricPart (curl (spaceJet E q)) i j) := by
  have hs (a b c : Axis) : Continuous (fun q => spaceJet E q a b c) := by
    simp_rw [← coordJet_eq_space h]
    exact continuous_coordJet h _ _ _
  have hc (i j : Axis) : Continuous (fun q => curl (spaceJet E q) i j) :=
    continuous_sum3 (fun a => continuous_sum3 (fun b => continuous_const.mul (hs a b j)))
  exact ((hc i j).add (hc j i)).div_const 2

theorem continuous_electricResidual {E B : CurvatureEnergy.Field}
    (he : ContDiff ℝ 1 (Function.uncurry E)) (hb : ContDiff ℝ 1 (Function.uncurry B))
    (i j : Axis) : Continuous (fun q => electricResidual E B q i j) := by
  have h := continuous_coordJet he (1,0) i j
  simp_rw [coordJet_eq_time he] at h
  exact h.sub (continuous_symCurl hb i j)

theorem continuous_magneticResidual {E B : CurvatureEnergy.Field}
    (he : ContDiff ℝ 1 (Function.uncurry E)) (hb : ContDiff ℝ 1 (Function.uncurry B))
    (i j : Axis) : Continuous (fun q => magneticResidual E B q i j) := by
  have h := continuous_coordJet hb (1,0) i j
  simp_rw [coordJet_eq_time hb] at h
  exact h.add (continuous_symCurl he i j)

/-- Compact tests supported strictly in the open diamond. -/
structure DiamondTest (R : ℝ) where
  f : Event → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ diamond R

theorem zero_on_diamond_of_testing {R : ℝ} {g : Event → ℝ} (hc : Continuous g)
    (h : ∀ φ : DiamondTest R, (∫ q, φ.f q * g q) = 0) :
    EqOn g 0 (diamond R) := by
  have hU := isOpen_diamond R
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) (hc.continuousOn.locallyIntegrableOn hU.measurableSet)
    (fun φ hs hk hu => h ⟨φ,hs,hk,hu⟩)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_iff' hU.measurableSet |>.2 hae) hU
    hc.continuousOn continuousOn_const

/-- Smooth solutions of the residual testing identities are classical
solutions on the diamond. No TT assumption is used in this implication. -/
theorem system_of_residual_tests {R : ℝ} {E B : CurvatureEnergy.Field}
    (he : ContDiff ℝ 1 (Function.uncurry E)) (hb : ContDiff ℝ 1 (Function.uncurry B))
    (hEs : ∀ t p i j, E t p i j = E t p j i) (hBs : ∀ t p i j, B t p i j = B t p j i)
    (hE : ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * electricResidual E B q i j) = 0)
    (hB : ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * magneticResidual E B q i j) = 0)
    {q : Event} (hq : q ∈ diamond R) : Nonempty (SymmetricSystemAt E B q.1 q.2) := by
  refine ⟨⟨spaceJet E q, spaceJet B q, hEs _ _, hBs _ _,
    space_jet_hasDerivAt he q, space_jet_hasDerivAt hb q, ?_, ?_⟩⟩
  · intro i j
    have hz : electricResidual E B q i j = 0 :=
      zero_on_diamond_of_testing (continuous_electricResidual he hb i j) (hE i j) hq
    exact (sub_eq_zero.mp hz) ▸ time_jet_hasDerivAt he q i j
  · intro i j
    have hz : magneticResidual E B q i j = 0 :=
      zero_on_diamond_of_testing (continuous_magneticResidual he hb i j) (hB i j) hq
    exact (eq_neg_of_add_eq_zero_left hz) ▸ time_jet_hasDerivAt hb q i j

#print axioms zero_on_diamond_of_testing
#print axioms system_of_residual_tests


/-- The real, componentwise spacetime curvature smearing. The support
condition is the only property used to compare already identified fields. -/
structure CurvatureTest (R : ℝ) where
  e : Event → Tensor ℝ
  b : Event → Tensor ℝ
  e_smooth : ContDiff ℝ ∞ e
  b_smooth : ContDiff ℝ ∞ b
  e_compact : HasCompactSupport e
  b_compact : HasCompactSupport b
  e_inside : tsupport e ⊆ diamond R
  b_inside : tsupport b ⊆ diamond R

def smear {R : ℝ} (φ : CurvatureTest R) (E B : CurvatureEnergy.Field) : ℝ :=
  ∫ q : Event, contract (φ.e q) (E q.1 q.2) + contract (φ.b q) (B q.1 q.2)

theorem smear_eq_of_local_eq {R : ℝ} (φ : CurvatureTest R)
    {E B E' B' : CurvatureEnergy.Field}
    (h : ∀ q ∈ diamond R, E q.1 q.2 = E' q.1 q.2 ∧ B q.1 q.2 = B' q.1 q.2) :
    smear φ E B = smear φ E' B' := by
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ diamond R
  · rw [(h q hq).1, (h q hq).2]
  · have hE : φ.e q = 0 := image_eq_zero_of_notMem_tsupport (fun he => hq (φ.e_inside he))
    have hB : φ.b q = 0 := image_eq_zero_of_notMem_tsupport (fun hb => hq (φ.b_inside hb))
    simp [hE, hB, contract, sum3]

/-- Curvature fields of a conformal variation and a candidate free
evolution agree on the diamond, once the two applications of the
equal-time formula and the weak variation equations have been checked. -/
theorem conformal_variation_eq_on_diamond {R : ℝ}
    {E B VE VB FE FB : CurvatureEnergy.Field}
    (hVE : ContDiff ℝ 1 (Function.uncurry VE)) (hVB : ContDiff ℝ 1 (Function.uncurry VB))
    (hFE : ContDiff ℝ 1 (Function.uncurry FE)) (hFB : ContDiff ℝ 1 (Function.uncurry FB))
    (hVs : ∀ t p i j, VE t p i j = VE t p j i)
    (hBs : ∀ t p i j, VB t p i j = VB t p j i)
    (hweakE : ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * electricResidual VE VB q i j) = 0)
    (hweakB : ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * magneticResidual VE VB q i j) = 0)
    (hfree : ∀ q ∈ diamond R, Nonempty (SymmetricSystemAt FE FB q.1 q.2))
    (hslice : ∀ p, Real.sqrt (sqLength p) < R → ∃ h : SymmetricSystemAt E B 0 p,
      VE 0 p = lieElectricSlice (sliceLapse R p) (sliceBoost R p)
        (symmetricPart (curl h.dB)) (B 0 p) ∧
      VB 0 p = lieMagneticSlice (sliceLapse R p) (sliceBoost R p)
        (E 0 p) (fun i j => -symmetricPart (curl h.dE) i j) ∧
      FE 0 p = sliceElectricRhs R B p h.dB ∧ FB 0 p = sliceMagneticRhs R E p h.dE) :
    ∀ q ∈ diamond R, VE q.1 q.2 = FE q.1 q.2 ∧ VB q.1 q.2 = FB q.1 q.2 := by
  intro q hq
  apply c1_curvature_eq_in_diamond VE VB FE FB hVE hVB hFE hFB
    (R := R) (t := q.1) (p := q.2) _ _ hq
  · intro s p hp
    exact ⟨system_of_residual_tests hVE hVB hVs hBs hweakE hweakB (q := (s,p)) hp,
      hfree (s,p) hp⟩
  · intro p hp
    obtain ⟨h, he, hb, hfe, hfb⟩ := hslice p hp
    obtain ⟨h₁,h₂⟩ := conformal_slice_from_system h R
    exact ⟨he.trans (h₁.trans hfe.symm), hb.trans (h₂.trans hfb.symm)⟩

/-- The two geometric inputs to the null-test argument are separated:
covariance transports V, while test transposition identifies the
residual pairing. Annular vectors are only paired against a smeared
derivative, never differentiated by the conformal generator. -/
theorem residual_tests_of_covariant_null {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Test EqTest : Type*} {R : ℝ}
    (V : Test → H) (Dtranspose : EqTest → Test) (T : ℝ → Test → Test)
    (U : ℝ → H →ₗ[ℂ] H) (dV : Test → H) (u : H)
    (hnull : ∀ ψ, V (Dtranspose ψ) = 0)
    (hcov : ∀ s φ, V (T s φ) = U s (V φ))
    (hdiff : ∀ φ, HasDerivAt (fun s => V (T s φ)) (dV φ) 0)
    (componentTest : Axis → Axis → DiamondTest R → EqTest)
    (residual : Event → Tensor ℝ)
    (htranspose : ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * residual q i j) =
      (inner ℂ (dV (Dtranspose (componentTest i j φ))) u).re) :
    ∀ i j (φ : DiamondTest R), (∫ q, φ.f q * residual q i j) = 0 := by
  intro i j φ
  rw [htranspose, LocalPairing.differentiated_null_test V Dtranspose T U dV hnull hcov hdiff,
    inner_zero_left, zero_re]

/-- Upon deriving the local field equality, transposition on real
spacetime smear generators yields the full complex formal adjoint
relation. Both smearing identifications are explicit inputs. -/
theorem formalAdjoint_of_local_field_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S A : H →ₗ.[ℂ] H) {R : ℝ}
    (D : Set S.domain) (hspan : Submodule.span ℂ D = ⊤)
    (φ : S.domain → CurvatureTest R)
    (VE VB FE FB : A.domain → CurvatureEnergy.Field)
    (hcomp : ∀ u q, q ∈ diamond R →
      VE u q.1 q.2 = FE u q.1 q.2 ∧ VB u q.1 q.2 = FB u q.1 q.2)
    (hleft : ∀ x ∈ D, ∀ u : A.domain,
      (inner ℂ (I • S x) (u : H)).re = smear (φ x) (VE u) (VB u))
    (hright : ∀ x ∈ D, ∀ u : A.domain,
      (inner ℂ (x : H) ((-I) • A u)).re = smear (φ x) (FE u) (FB u)) :
    S.IsFormalAdjoint A := by
  apply LocalPairing.formalAdjoint_of_real_pairing_on_generators S A D hspan
  intro x hx u
  rw [hleft x hx u, hright x hx u]
  exact smear_eq_of_local_eq (φ x) (hcomp u)

#print axioms conformal_variation_eq_on_diamond
#print axioms residual_tests_of_covariant_null
#print axioms formalAdjoint_of_local_field_comparison

end Graviton.ConformalVariation
