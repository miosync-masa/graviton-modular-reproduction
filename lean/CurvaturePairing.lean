import CurvatureResidualProbe
import ConformalCoreSlice

/-! Bridge the actual spacetime chart of the smearing to the real
curvature fields used in local uniqueness. -/
noncomputable section

open scoped SchwartzMap ContDiff
open MeasureTheory Set Complex Graviton.Axis

namespace Graviton.CurvaturePairing

open SchwartzFourier ConformalVariation CurvatureEnergy CurvatureIntegral ConformalCoreSlice LocalEnergy

local instance : Fintype Axis := Fintype.ofEquiv (Fin 3) axisFin.symm

def axisPositionCLM : Space →L[ℝ] Position :=
  ContinuousLinearMap.pi (fun i => PiLp.proj 2 (fun _ : Fin 3 => ℝ) (index i))

def eventCoords : SpacetimeFrequency →L[ℝ] Event :=
  (ContinuousLinearMap.fst ℝ ℝ Space).prod
    (axisPositionCLM.comp (ContinuousLinearMap.snd ℝ ℝ Space))

def eventToChart (q : Event) : SpacetimeFrequency :=
  (q.1, WithLp.toLp 2 (fun i => q.2 (axisFin.symm i)))

@[simp] theorem eventCoords_eventToChart (q : Event) :
    eventCoords (eventToChart q) = q := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    cases i <;> rfl

@[simp] theorem eventCoords_time : eventCoords (1,0) = (1,0) := by
  apply Prod.ext rfl
  funext i
  rfl

@[simp] theorem eventCoords_space (a : Axis) :
    eventCoords (0,basis a) = (0,axisUnit a) := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    cases a <;> cases i <;> simp [eventCoords, axisPositionCLM, axisUnit, basis, index,
    EuclideanSpace.single_apply]

def chartDiamond (R : ℝ) : Set SpacetimeFrequency := eventCoords ⁻¹' diamond R

theorem chartDiamond_isOpen (R : ℝ) : IsOpen (chartDiamond R) :=
  (isOpen_diamond R).preimage eventCoords.continuous

def realChart (E : CurvatureEnergy.Field) : ChartField :=
  fun w i j => (E (eventCoords w).1 (eventCoords w).2 i j : ℂ)

theorem realChart_C1 {E : CurvatureEnergy.Field} (hE : ContDiff ℝ 1 (Function.uncurry E)) :
    ChartC1 (realChart E) := by
  intro i j
  exact Complex.ofRealCLM.contDiff.comp ((c1_component hE i j).comp eventCoords.contDiff)

theorem realChart_derivative {E : CurvatureEnergy.Field} (hE : ContDiff ℝ 1 (Function.uncurry E))
    (d w : SpacetimeFrequency) (i j : Axis) :
    fieldD d (realChart E) w i j = (coordJet E (eventCoords d) (eventCoords w) i j : ℂ) := by
  have h := ((c1_component hE i j).differentiable (by decide) (eventCoords w)).hasFDerivAt
  have h' := Complex.ofRealCLM.hasFDerivAt.comp w (h.comp w eventCoords.hasFDerivAt)
  change fderiv ℝ ((Complex.ofRealCLM : ℝ → ℂ) ∘
    ((fun q : Event => E q.1 q.2 i j) ∘ (eventCoords : SpacetimeFrequency → Event))) w d = _
  rw [h'.fderiv]
  rfl

private theorem cast_eps (i a b : Axis) : ((eps i a b : ℝ) : ℂ) = eps i a b := by
  cases i <;> cases a <;> cases b <;> simp [eps]

private theorem realChart_curl {E : CurvatureEnergy.Field} (hE : ContDiff ℝ 1 (Function.uncurry E))
    (w : SpacetimeFrequency) (i j : Axis) :
    fieldCurl (realChart E) w i j =
      (curl (spaceJet E (eventCoords w)) i j : ℂ) := by
  simp only [fieldCurl, curl, columnCurl, realChart_derivative hE, eventCoords_space,
    coordJet_eq_space hE, sum3]
  push_cast
  simp only [cast_eps]

theorem chartResidual_real {E B : CurvatureEnergy.Field}
    (he : ContDiff ℝ 1 (Function.uncurry E)) (hb : ContDiff ℝ 1 (Function.uncurry B))
    (w : SpacetimeFrequency) (i j : Axis) :
    chartResidualE (realChart E) (realChart B) w i j = (electricResidual E B (eventCoords w) i j : ℂ) ∧
    chartResidualB (realChart E) (realChart B) w i j = (magneticResidual E B (eventCoords w) i j : ℂ) := by
  constructor <;>
    simp only [chartResidualE, chartResidualB, electricResidual, magneticResidual,
      Pi.sub_apply, Pi.add_apply, realChart_derivative he, realChart_derivative hb,
      eventCoords_time, coordJet_eq_time he, coordJet_eq_time hb, symTensor, symmetricPart,
      realChart_curl he, realChart_curl hb] <;> push_cast <;> ring

private theorem timeJet_symm {E : CurvatureEnergy.Field} (h : ∀ t p i j, E t p i j = E t p j i)
    (q : Event) (i j : Axis) : timeJet E q i j = timeJet E q j i := by
  unfold timeJet
  congr 1
  funext t
  exact h t q.2 i j

/-- The concrete weak test equation in the spacetime smearing chart
implies the classical symmetric E/B system in the diamond coordinates. -/
theorem system_of_chart_weak {R : ℝ} {E B : CurvatureEnergy.Field}
    (he : ContDiff ℝ 1 (Function.uncurry E)) (hb : ContDiff ℝ 1 (Function.uncurry B))
    (hEs : ∀ t p i j, E t p i j = E t p j i) (hBs : ∀ t p i j, B t p i j = B t p j i)
    (hweak : ∀ φ : LocalTestPair (chartDiamond R), φ.IsReal →
      (chartSmear φ.e φ.b (chartResidualE (realChart E) (realChart B))
        (chartResidualB (realChart E) (realChart B))).re = 0)
    {q : Event} (hq : q ∈ diamond R) : Nonempty (SymmetricSystemAt E B q.1 q.2) := by
  let RE := chartResidualE (realChart E) (realChart B)
  let RB := chartResidualB (realChart E) (realChart B)
  have heq (w : SpacetimeFrequency) (i j : Axis) := (chartResidual_real he hb w i j).1
  have hbq (w : SpacetimeFrequency) (i j : Axis) := (chartResidual_real he hb w i j).2
  have hcE (i j : Axis) : Continuous (fun w => RE w i j) := by
    simp_rw [RE, heq]
    exact Complex.continuous_ofReal.comp ((continuous_electricResidual he hb i j).comp eventCoords.continuous)
  have hcB (i j : Axis) : Continuous (fun w => RB w i j) := by
    simp_rw [RB, hbq]
    exact Complex.continuous_ofReal.comp ((continuous_magneticResidual he hb i j).comp eventCoords.continuous)
  have hsE (w : SpacetimeFrequency) (i j : Axis) : RE w i j = RE w j i := by
    simp only [RE, heq, electricResidual, timeJet_symm hEs _ i j, symmetricPart]
    ring_nf
  have hsB (w : SpacetimeFrequency) (i j : Axis) : RB w i j = RB w j i := by
    simp only [RB, hbq, magneticResidual, timeJet_symm hBs _ i j, symmetricPart]
    ring_nf
  have hw : eventToChart q ∈ chartDiamond R := by simpa [chartDiamond] using hq
  obtain ⟨h₁,h₂⟩ := chartResidual_re_zero_of_weak (chartDiamond_isOpen R) RE RB
    hcE hcB hsE hsB hweak hw
  refine ⟨⟨spaceJet E q, spaceJet B q, hEs _ _, hBs _ _,
    space_jet_hasDerivAt he q, space_jet_hasDerivAt hb q, ?_, ?_⟩⟩
  · intro i j
    have hz : electricResidual E B q i j = 0 := by simpa [RE, heq] using h₁ i j
    exact (sub_eq_zero.mp hz) ▸ time_jet_hasDerivAt he q i j
  · intro i j
    have hz : magneticResidual E B q i j = 0 := by simpa [RB, hbq] using h₂ i j
    exact (eq_neg_of_add_eq_zero_left hz) ▸ time_jet_hasDerivAt hb q i j

#print axioms system_of_chart_weak


/-- A local equality of the fields can be smeared without any claims
about either field outside the supports of the physical tests. -/
theorem chartSmear_eq_of_local {U : Set SpacetimeFrequency} (φ : LocalTestPair U)
    {E B E' B' : ChartField} (h : ∀ w ∈ U, E w = E' w ∧ B w = B' w) :
    chartSmear φ.e φ.b E B = chartSmear φ.e φ.b E' B' := by
  unfold chartSmear
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ U
  · rw [(h w hw).1, (h w hw).2]
  · have he (i j : Axis) : φ.e i j w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hw (φ.insideE i j hh))
    have hb (i j : Axis) : φ.b i j w = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hw (φ.insideB i j hh))
    simp [cContract, evalTests, sum3, he, hb]

/-- The two classical fields used for an annular datum, its
infinitesimal conformal variation, and the free comparison field.
The slice equality is the input proved on concrete canonical data;
it must be supplied for the chosen realization of free evolution. -/
structure ComparisonFields (R : ℝ) where
  E : CurvatureEnergy.Field
  B : CurvatureEnergy.Field
  VE : CurvatureEnergy.Field
  VB : CurvatureEnergy.Field
  FE : CurvatureEnergy.Field
  FB : CurvatureEnergy.Field
  cVE : ContDiff ℝ 1 (Function.uncurry VE)
  cVB : ContDiff ℝ 1 (Function.uncurry VB)
  cFE : ContDiff ℝ 1 (Function.uncurry FE)
  cFB : ContDiff ℝ 1 (Function.uncurry FB)
  symVE : ∀ t p i j, VE t p i j = VE t p j i
  symVB : ∀ t p i j, VB t p i j = VB t p j i
  freeSystem : ∀ q ∈ diamond R, Nonempty (SymmetricSystemAt FE FB q.1 q.2)
  slice : ∀ p, Real.sqrt (sqLength p) < R → VE 0 p = FE 0 p ∧ VB 0 p = FB 0 p

/-- Local generator pairing in a physical Hilbert realization. The
inputs are the geometric test-flow action and its transpose, the
identification of the real smearing pairing with the realized
one-particle inner product, and the free comparison's slice data.
No formal-adjoint relation or generator domain assumption on the
annular datum is used as an input. -/
theorem local_generator_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : ℝ) (S A : H →ₗ.[ℂ] H)
    (embed : H →ₗᵢ[ℂ] FourierTensorL2)
    (v : LocalTestPair (chartDiamond R) → S.domain)
    (hv : ∀ φ, embed (v φ : H) = φ.vector)
    (hspan : Submodule.span ℂ (v '' {φ | φ.IsReal}) = ⊤)
    (T : ℝ → LocalTestPair (chartDiamond R) → LocalTestPair (chartDiamond R))
    (dT : LocalTestPair (chartDiamond R) → LocalTestPair (chartDiamond R))
    (U : ℝ → H →ₗ[ℂ] H)
    (hcov : ∀ s φ, (v (T s φ) : H) = U s (v φ : H))
    (hgen : ∀ φ, HasDerivAt (fun s => U s (v φ : H)) (I • S (v φ)) 0)
    (hdiff : ∀ φ, HasDerivAt (fun s => (v (T s φ) : H)) (v (dT φ) : H) 0)
    (C : A.domain → ComparisonFields R)
    (hReal : ∀ φ, φ.IsReal → (dT φ).IsReal)
    (hInput : ∀ φ u, φ.IsReal → (chartSmear φ.e φ.b (realChart (C u).E) (realChart (C u).B)).re =
      (inner ℂ (v φ : H) (u : H)).re)
    (hOutput : ∀ φ u, φ.IsReal → (chartSmear φ.e φ.b (realChart (C u).FE) (realChart (C u).FB)).re =
      (inner ℂ (v φ : H) ((-I) • A u)).re)
    (hDual : ∀ φ u, φ.IsReal →
      chartSmear φ.e φ.b (realChart (C u).VE) (realChart (C u).VB) =
      chartSmear (dT φ).e (dT φ).b (realChart (C u).E) (realChart (C u).B)) :
    S.IsFormalAdjoint A := by
  let V := fun φ : LocalTestPair (chartDiamond R) => (v φ : H)
  have hn (ψ : LocalTestPair (chartDiamond R)) : V ψ.transpose = 0 := by
    apply embed.injective
    change embed (v ψ.transpose : H) = embed 0
    rw [hv, LocalTestPair.transpose_vector_zero, map_zero]
  have hgen' (φ : LocalTestPair (chartDiamond R)) : (v (dT φ) : H) = I • S (v φ) := by
    have he := hdiff φ
    simp_rw [hcov] at he
    exact he.unique (hgen φ)
  apply Graviton.LocalPairing.formalAdjoint_of_real_pairing_on_generators S A (v '' {φ | φ.IsReal}) hspan
  rintro _ ⟨φ,hφ,rfl⟩ u
  let F := C u
  have hWeak (ψ : LocalTestPair (chartDiamond R)) (hψ : ψ.IsReal) :
      (chartSmear ψ.e ψ.b (chartResidualE (realChart F.VE) (realChart F.VB))
        (chartResidualB (realChart F.VE) (realChart F.VB))).re = 0 := by
    have hsE (w : SpacetimeFrequency) (i j : Axis) :
        realChart F.VE w i j = realChart F.VE w j i :=
      congrArg Complex.ofReal (F.symVE _ _ i j)
    have hsB (w : SpacetimeFrequency) (i j : Axis) :
        realChart F.VB w i j = realChart F.VB w j i :=
      congrArg Complex.ofReal (F.symVB _ _ i j)
    rw [freeTranspose_chartSmear ψ.e ψ.b ψ.compactE ψ.compactB ψ.symE ψ.symB
      _ _ (realChart_C1 F.cVE) (realChart_C1 F.cVB) hsE hsB]
    change (chartSmear ψ.transpose.e ψ.transpose.b (realChart F.VE) (realChart F.VB)).re = 0
    rw [hDual ψ.transpose u hψ.transpose, hInput (dT ψ.transpose) u (hReal _ hψ.transpose)]
    have hz := Graviton.LocalPairing.differentiated_null_test V LocalTestPair.transpose
      T U (fun ψ => V (dT ψ)) hn hcov hdiff ψ
    change (inner ℂ (V (dT ψ.transpose)) (u : H)).re = 0
    rw [hz, inner_zero_left, zero_re]
  have hCompare (q : Event) (hq : q ∈ diamond R) :
      F.VE q.1 q.2 = F.FE q.1 q.2 ∧ F.VB q.1 q.2 = F.FB q.1 q.2 :=
    c1_curvature_eq_in_diamond F.VE F.VB F.FE F.FB F.cVE F.cVB F.cFE F.cFB
      (fun s p hp => ⟨system_of_chart_weak F.cVE F.cVB F.symVE F.symVB hWeak (q := (s,p)) hp,
        F.freeSystem (s,p) hp⟩) F.slice hq
  have hSm := chartSmear_eq_of_local φ
    (E := realChart F.VE) (B := realChart F.VB) (E' := realChart F.FE) (B' := realChart F.FB)
    (fun w hw => by
      obtain ⟨he,hb⟩ := hCompare (eventCoords w) hw
      exact ⟨funext fun i => funext fun j => congrArg Complex.ofReal (congrFun (congrFun he i) j),
        funext fun i => funext fun j => congrArg Complex.ofReal (congrFun (congrFun hb i) j)⟩)
  rw [← hgen' φ, ← hInput (dT φ) u (hReal _ hφ), ← hDual φ u hφ, ← hOutput φ u hφ]
  exact congrArg Complex.re hSm

#print axioms local_generator_pairing

end Graviton.CurvaturePairing
