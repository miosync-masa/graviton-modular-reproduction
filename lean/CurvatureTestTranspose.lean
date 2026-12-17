import FreeNullTest
import ConformalVariation

/-! Componentwise compact-test transposition for the symmetric free
electric/magnetic equations, in the actual spacetime Fourier chart. -/
noncomputable section

open scoped SchwartzMap ContDiff
open MeasureTheory Set Complex Graviton.Axis

namespace Graviton.SchwartzFourier

abbrev ChartField := SpacetimeFrequency → Tensor ℂ

def cContract (S T : Tensor ℂ) : ℂ := sum3 (fun i => sum3 (fun j => S i j * T i j))

def evalTests (P : SpacetimeTensor) (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => P i j w

abbrev CompactComponents (P : SpacetimeTensor) : Prop :=
  ∀ i j, HasCompactSupport (P i j : SpacetimeFrequency → ℂ)

abbrev ChartC1 (F : ChartField) : Prop :=
  ∀ i j, ContDiff ℝ 1 (fun w => F w i j)

def fieldD (v : SpacetimeFrequency) (F : ChartField) (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => fderiv ℝ (fun z => F z i j) w v

def fieldCurl (F : ChartField) (w : SpacetimeFrequency) : Tensor ℂ :=
  fun i j => sum3 (fun a => sum3 (fun b => eps i a b * fieldD (0,basis a) F w b j))

private theorem continuous_fieldD (v : SpacetimeFrequency) {F : ChartField}
    (hF : ChartC1 F) (i j : Axis) :
    Continuous (fun w => fieldD v F w i j) :=
  ((hF i j).continuous_fderiv le_rfl).clm_apply continuous_const

private theorem integral_sum3 {f : Axis → SpacetimeFrequency → ℂ}
    (h : ∀ i, Integrable (f i)) :
    (∫ w, sum3 (fun i => f i w)) = sum3 (fun i => ∫ w, f i w) := by
  change (∫ w, (f x + f y) w + f z w) = _
  rw [integral_add ((h x).add (h y)) (h z), integral_add' (h x) (h y)]
  rfl

private theorem integrable_sum3 {f : Axis → SpacetimeFrequency → ℂ}
    (h : ∀ i, Integrable (f i)) : Integrable (fun w => sum3 (fun i => f i w)) :=
  ((h x).add (h y)).add (h z)

private theorem test_mul_integrable (f : SpacetimeSchwartz)
    (hf : HasCompactSupport (f : SpacetimeFrequency → ℂ))
    {g : SpacetimeFrequency → ℂ} (hg : Continuous g) :
    Integrable (fun w => f w * g w) :=
  (f.continuous.mul hg).integrable_of_hasCompactSupport hf.mul_right

theorem spacetimeDirectional_compact (v : SpacetimeFrequency)
    (f : SpacetimeSchwartz) (hf : HasCompactSupport (f : SpacetimeFrequency → ℂ)) :
    HasCompactSupport (spacetimeDirectional v f : SpacetimeFrequency → ℂ) :=
  hf.fderiv_apply ℝ v

private theorem rawTestCurl_compact (P : SpacetimeTensor) (hP : CompactComponents P) :
    CompactComponents (rawTestCurl P) := by
  intro i j
  cases i <;> exact (spacetimeDirectional_compact _ _ (hP _ _)).sub
    (spacetimeDirectional_compact _ _ (hP _ _))

private theorem rawTestCurl_eval (P : SpacetimeTensor) (w : SpacetimeFrequency) (i j : Axis) :
    rawTestCurl P i j w =
      sum3 (fun a => sum3 (fun b => eps i a b * testSpace a (P b j) w)) := by
  cases i <;> simp [rawTestCurl, sum3, eps, sub_eq_add_neg]; ring

private theorem sum3_swap (f : Axis → Axis → ℂ) :
    sum3 (fun i => sum3 (f i)) = sum3 (fun j => sum3 (fun i => f i j)) := by
  simp only [sum3]
  ring

private theorem cContract_sym_right (S T : Tensor ℂ) (hS : ∀ i j, S i j = S j i) :
    cContract S (symTensor T) = cContract S T := by
  simp only [cContract, symTensor, sum3, hS y x, hS z x, hS z y]
  ring

private theorem cContract_sym_left (S T : Tensor ℂ) (hT : ∀ i j, T i j = T j i) :
    cContract (symTensor S) T = cContract S T := by
  simp only [cContract, symTensor, sum3, hT y x, hT z x, hT z y]
  ring

/-- The column curl is formally self-adjoint before symmetrization.
The minus from integration by parts cancels the Levi-Civita sign. -/
theorem raw_curl_transpose (P : SpacetimeTensor) (hP : CompactComponents P)
    (F : ChartField) (hF : ChartC1 F) :
    (∫ w, cContract (evalTests P w) (fieldCurl F w)) =
      ∫ w, cContract (evalTests (rawTestCurl P) w) (F w) := by
  let L := fun (i j a b : Axis) (w : SpacetimeFrequency) =>
    eps i a b * (P i j w * fieldD (0,basis a) F w b j)
  let M := fun (i j a b : Axis) (w : SpacetimeFrequency) =>
    eps b a i * (testSpace a (P i j) w * F w b j)
  have hL (i j a b : Axis) : Integrable (L i j a b) :=
    (test_mul_integrable (P i j) (hP i j) (continuous_fieldD _ hF b j)).const_mul _
  have hM (i j a b : Axis) : Integrable (M i j a b) :=
    (test_mul_integrable (testSpace a (P i j))
      (spacetimeDirectional_compact _ _ (hP i j)) (hF b j).continuous).const_mul _
  have hIBP (i j a b : Axis) : (∫ w, L i j a b w) = ∫ w, M i j a b w := by
    unfold L M
    rw [integral_const_mul, integral_const_mul]
    have h := compactTest_directional_transpose (0,basis a) (P i j) (hP i j)
      (fun w => F w b j) (hF b j)
    change (∫ w, P i j w * fieldD (0,basis a) F w b j) =
      -(∫ w, testSpace a (P i j) w * F w b j) at h
    rw [h]
    have he : (eps b a i : ℂ) = -eps i a b := by
      cases i <;> cases a <;> cases b <;> simp [eps]
    rw [he]
    ring
  have hfl (w : SpacetimeFrequency) :
      cContract (evalTests P w) (fieldCurl F w) =
        sum3 (fun i => sum3 (fun j => sum3 (fun a => sum3 (fun b => L i j a b w)))) := by
    simp only [cContract, evalTests, fieldCurl, L, sum3]
    ring
  have hfm (w : SpacetimeFrequency) :
      cContract (evalTests (rawTestCurl P) w) (F w) =
        sum3 (fun i => sum3 (fun j => sum3 (fun a => sum3 (fun b => M i j a b w)))) := by
    simp only [cContract, evalTests, rawTestCurl_eval, M, sum3]
    ring
  simp_rw [hfl, hfm]
  rw [integral_sum3 (fun i => integrable_sum3 (fun j => integrable_sum3
    (fun a => integrable_sum3 (hL i j a)))),
    integral_sum3 (fun i => integrable_sum3 (fun j => integrable_sum3
    (fun a => integrable_sum3 (hM i j a))))]
  simp_rw [integral_sum3 (fun j => integrable_sum3 (fun a => integrable_sum3 (hL _ j a))),
    integral_sum3 (fun a => integrable_sum3 (hL _ _ a)), integral_sum3 (hL _ _ _),
    integral_sum3 (fun j => integrable_sum3 (fun a => integrable_sum3 (hM _ j a))),
    integral_sum3 (fun a => integrable_sum3 (hM _ _ a)), integral_sum3 (hM _ _ _), hIBP]

#print axioms raw_curl_transpose


private theorem cContract_integrable (P : SpacetimeTensor) (hP : CompactComponents P)
    (F : ChartField) (hF : ∀ i j, Continuous (fun w => F w i j)) :
    Integrable (fun w => cContract (evalTests P w) (F w)) :=
  integrable_sum3 (fun i => integrable_sum3 (fun j =>
    test_mul_integrable (P i j) (hP i j) (hF i j)))

private theorem continuous_sum3' {f : Axis → SpacetimeFrequency → ℂ}
    (h : ∀ i, Continuous (f i)) : Continuous (fun w => sum3 (fun i => f i w)) :=
  ((h x).add (h y)).add (h z)

private theorem fieldCurl_continuous {F : ChartField} (hF : ChartC1 F) (i j : Axis) :
    Continuous (fun w => fieldCurl F w i j) :=
  continuous_sum3' (fun a => continuous_sum3' (fun b =>
    continuous_const.mul (continuous_fieldD (0,basis a) hF b j)))

private theorem evalTestSymCurl (P : SpacetimeTensor) (w : SpacetimeFrequency) :
    evalTests (symTestCurl P) w = symTensor (evalTests (rawTestCurl P) w) := by
  funext i j
  simp only [evalTests, symTestCurl, symTensor, SchwartzMap.smul_apply, SchwartzMap.add_apply,
    smul_eq_mul, div_eq_mul_inv, one_mul]
  ring

theorem sym_curl_transpose (P : SpacetimeTensor) (hP : CompactComponents P)
    (hPs : SymmetricTests P) (F : ChartField) (hF : ChartC1 F)
    (hFs : ∀ w i j, F w i j = F w j i) :
    (∫ w, cContract (evalTests P w) (symTensor (fieldCurl F w))) =
      ∫ w, cContract (evalTests (symTestCurl P) w) (F w) := by
  have he (w : SpacetimeFrequency) : cContract (evalTests P w) (symTensor (fieldCurl F w)) =
      cContract (evalTests P w) (fieldCurl F w) :=
    cContract_sym_right _ _ (fun i j => congrArg (fun f : SpacetimeSchwartz => f w) (hPs i j))
  simp_rw [he, evalTestSymCurl, cContract_sym_left _ _ (hFs _)]
  exact raw_curl_transpose P hP F hF

theorem testDirectional_transpose (v : SpacetimeFrequency)
    (P : SpacetimeTensor) (hP : CompactComponents P) (F : ChartField) (hF : ChartC1 F) :
    (∫ w, cContract (evalTests P w) (fieldD v F w)) =
      -∫ w, cContract (evalTests (fun i j => spacetimeDirectional v (P i j)) w) (F w) := by
  have h1 (i j : Axis) : Integrable (fun w => P i j w * fieldD v F w i j) :=
    test_mul_integrable (P i j) (hP i j) (continuous_fieldD v hF i j)
  have h2 (i j : Axis) : Integrable (fun w => spacetimeDirectional v (P i j) w * F w i j) :=
    test_mul_integrable (spacetimeDirectional v (P i j))
      (spacetimeDirectional_compact _ _ (hP i j)) (hF i j).continuous
  have he (i j : Axis) : (∫ w, P i j w * fieldD v F w i j) =
      -∫ w, spacetimeDirectional v (P i j) w * F w i j :=
    compactTest_directional_transpose v (P i j) (hP i j) (fun w => F w i j) (hF i j)
  unfold cContract evalTests
  rw [integral_sum3 (fun i => integrable_sum3 (h1 i)),
    integral_sum3 (fun i => integrable_sum3 (h2 i))]
  simp_rw [integral_sum3 (h1 _), integral_sum3 (h2 _), he]
  simp only [sum3]
  ring

def chartResidualE (E B : ChartField) (w : SpacetimeFrequency) : Tensor ℂ :=
  fieldD (1,0) E w - symTensor (fieldCurl B w)

def chartResidualB (E B : ChartField) (w : SpacetimeFrequency) : Tensor ℂ :=
  fieldD (1,0) B w + symTensor (fieldCurl E w)

def chartSmear (P Q : SpacetimeTensor) (E B : ChartField) : ℂ :=
  ∫ w, cContract (evalTests P w) (E w) + cContract (evalTests Q w) (B w)

/-- The actual tensor equation transpose, with both time and spatial
integrations by parts. Neither field is required to decay at infinity. -/
theorem freeTranspose_chartSmear (P Q : SpacetimeTensor)
    (hP : CompactComponents P) (hQ : CompactComponents Q)
    (hPs : SymmetricTests P) (hQs : SymmetricTests Q)
    (E B : ChartField) (hE : ChartC1 E) (hB : ChartC1 B)
    (hEs : ∀ w i j, E w i j = E w j i) (hBs : ∀ w i j, B w i j = B w j i) :
    chartSmear P Q (chartResidualE E B) (chartResidualB E B) =
      chartSmear (freeTransposeE P Q) (freeTransposeB P Q) E B := by
  let a := fun w => cContract (evalTests P w) (fieldD (1,0) E w)
  let b := fun w => cContract (evalTests P w) (symTensor (fieldCurl B w))
  let c := fun w => cContract (evalTests Q w) (fieldD (1,0) B w)
  let d := fun w => cContract (evalTests Q w) (symTensor (fieldCurl E w))
  let a' := fun w => cContract (evalTests (fun i j => testTime (P i j)) w) (E w)
  let b' := fun w => cContract (evalTests (symTestCurl P) w) (B w)
  let c' := fun w => cContract (evalTests (fun i j => testTime (Q i j)) w) (B w)
  let d' := fun w => cContract (evalTests (symTestCurl Q) w) (E w)
  have hc (F : ChartField) (hF : ChartC1 F) (i j : Axis) :
      Continuous (fun w => symTensor (fieldCurl F w) i j) :=
    ((fieldCurl_continuous hF i j).add (fieldCurl_continuous hF j i)).div_const 2
  have hiS (T : SpacetimeTensor) (hT : CompactComponents T) :
      CompactComponents (symTestCurl T) := by
    intro i j
    have h := rawTestCurl_compact T hT
    have hc := ((h i j).add (h j i)).smul_left
      (f := fun _ : SpacetimeFrequency => (1/2 : ℂ))
    exact hc
  have ha : Integrable a := cContract_integrable P hP _ (continuous_fieldD _ hE)
  have hb : Integrable b := cContract_integrable P hP _ (hc B hB)
  have hc0 : Integrable c := cContract_integrable Q hQ _ (continuous_fieldD _ hB)
  have hd : Integrable d := cContract_integrable Q hQ _ (hc E hE)
  have ha' : Integrable a' := cContract_integrable _ (fun i j =>
    spacetimeDirectional_compact _ _ (hP i j)) _ (fun i j => (hE i j).continuous)
  have hb' : Integrable b' := cContract_integrable _ (hiS P hP) _ (fun i j => (hB i j).continuous)
  have hc' : Integrable c' := cContract_integrable _ (fun i j =>
    spacetimeDirectional_compact _ _ (hQ i j)) _ (fun i j => (hB i j).continuous)
  have hd' : Integrable d' := cContract_integrable _ (hiS Q hQ) _ (fun i j => (hE i j).continuous)
  have hl : chartSmear P Q (chartResidualE E B) (chartResidualB E B) =
      ∫ w, (a w - b w) + (c w + d w) := by
    unfold chartSmear
    apply integral_congr_ae
    filter_upwards with w
    simp only [a,b,c,d, chartResidualE, chartResidualB, cContract, sum3, Pi.add_apply, Pi.sub_apply]
    ring
  have hr : chartSmear (freeTransposeE P Q) (freeTransposeB P Q) E B =
      ∫ w, (-a' w + d' w) + (-c' w - b' w) := by
    unfold chartSmear
    apply integral_congr_ae
    filter_upwards with w
    simp only [a',b',c',d', evalTests, freeTransposeE, freeTransposeB, cContract, sum3,
      SchwartzMap.add_apply, SchwartzMap.sub_apply, SchwartzMap.neg_apply]
    ring
  have ht1 : (∫ w, a w) = -∫ w, a' w := testDirectional_transpose (1,0) P hP E hE
  have ht2 : (∫ w, c w) = -∫ w, c' w := testDirectional_transpose (1,0) Q hQ B hB
  have ht3 : (∫ w, b w) = ∫ w, b' w := sym_curl_transpose P hP hPs B hB hBs
  have ht4 : (∫ w, d w) = ∫ w, d' w := sym_curl_transpose Q hQ hQs E hE hEs
  rw [hl, hr]
  change (∫ w, ((a - b) + (c + d)) w) = ∫ w, ((-a' + d') + (-c' - b')) w
  rw [integral_add' (ha.sub hb) (hc0.add hd), integral_sub' ha hb,
    integral_add' hc0 hd, integral_add' (ha'.neg.add hd') (hc'.neg.sub hb'),
    integral_add' ha'.neg hd', integral_sub' hc'.neg hb', integral_neg', integral_neg',
    ht1, ht2, ht3, ht4]
  ring

#print axioms testDirectional_transpose
#print axioms freeTranspose_chartSmear


/-- Symmetric compact Schwartz tests supported in a prescribed open
region of the actual spacetime smearing chart. -/
structure LocalTestPair (U : Set SpacetimeFrequency) where
  e : SpacetimeTensor
  b : SpacetimeTensor
  symE : SymmetricTests e
  symB : SymmetricTests b
  compactE : CompactComponents e
  compactB : CompactComponents b
  insideE : ∀ i j, tsupport (e i j : SpacetimeFrequency → ℂ) ⊆ U
  insideB : ∀ i j, tsupport (b i j : SpacetimeFrequency → ℂ) ⊆ U

def LocalTestPair.vector {U : Set SpacetimeFrequency} (φ : LocalTestPair U) : FourierTensorL2 :=
  timeSmearingL2 φ.e φ.b φ.symE φ.symB

def LocalTestPair.transpose {U : Set SpacetimeFrequency} (φ : LocalTestPair U) : LocalTestPair U := by
  let K := ⋃ i : Axis, ⋃ j : Axis,
    tsupport (φ.e i j : SpacetimeFrequency → ℂ) ∪ tsupport (φ.b i j : SpacetimeFrequency → ℂ)
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_iUnion (fun j =>
    (φ.compactE i j).union (φ.compactB i j)))
  have he (i j : Axis) : tsupport (φ.e i j : SpacetimeFrequency → ℂ) ⊆ K :=
    fun _ h => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, Or.inl h⟩⟩
  have hb (i j : Axis) : tsupport (φ.b i j : SpacetimeFrequency → ℂ) ⊆ K :=
    fun _ h => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, Or.inr h⟩⟩
  have hU : K ⊆ U := by
    intro w hw
    obtain ⟨i,j,hw'⟩ : ∃ i j, w ∈ tsupport (φ.e i j : SpacetimeFrequency → ℂ) ∪
        tsupport (φ.b i j : SpacetimeFrequency → ℂ) := by simpa [K] using hw
    exact hw'.elim (fun h => φ.insideE i j h) (fun h => φ.insideB i j h)
  have htr := freeTranspose_support hK.isClosed φ.e φ.b he hb
  exact ⟨freeTransposeE φ.e φ.b, freeTransposeB φ.e φ.b,
    freeTransposeE_symmetric φ.e φ.b φ.symE, freeTransposeB_symmetric φ.e φ.b φ.symB,
    fun i j => hK.of_isClosed_subset isClosed_closure (htr i j).1,
    fun i j => hK.of_isClosed_subset isClosed_closure (htr i j).2,
    fun i j => (htr i j).1.trans hU, fun i j => (htr i j).2.trans hU⟩

theorem LocalTestPair.transpose_vector_zero {U : Set SpacetimeFrequency} (φ : LocalTestPair U) :
    φ.transpose.vector = 0 :=
  timeSmearingL2_freeTranspose_zero φ.e φ.b φ.symE φ.symB

/-- Covariance and the classical field/test transpose force the actual
weak E/B equation of the variation. Covariance is posed on localized
tests, and there is no conformal-domain hypothesis on the vector being
paired against them. -/
theorem covariant_variation_weak {U : Set SpacetimeFrequency}
    (T : ℝ → LocalTestPair U → LocalTestPair U)
    (flow : ℝ → FourierTensorL2 →ₗ[ℂ] FourierTensorL2)
    (dT : LocalTestPair U → LocalTestPair U) (u : FourierTensorL2)
    (hcov : ∀ s φ, (T s φ).vector = flow s φ.vector)
    (hdiff : ∀ φ, HasDerivAt (fun s => (T s φ).vector) (dT φ).vector 0)
    (E B V_E V_B : ChartField)
    (hVE : ChartC1 V_E) (hVB : ChartC1 V_B)
    (hVEs : ∀ w i j, V_E w i j = V_E w j i) (hVBs : ∀ w i j, V_B w i j = V_B w j i)
    (hsmear : ∀ φ : LocalTestPair U, (chartSmear φ.e φ.b E B).re =
      (inner ℂ φ.vector u).re)
    (hdual : ∀ φ : LocalTestPair U,
      chartSmear φ.e φ.b V_E V_B = chartSmear (dT φ).e (dT φ).b E B) :
    ∀ φ : LocalTestPair U,
      (chartSmear φ.e φ.b (chartResidualE V_E V_B) (chartResidualB V_E V_B)).re = 0 := by
  intro φ
  rw [freeTranspose_chartSmear φ.e φ.b φ.compactE φ.compactB φ.symE φ.symB
    V_E V_B hVE hVB hVEs hVBs]
  change (chartSmear φ.transpose.e φ.transpose.b V_E V_B).re = 0
  rw [hdual, hsmear]
  have hz := Graviton.LocalPairing.differentiated_null_test
    (fun ψ : LocalTestPair U => ψ.vector) LocalTestPair.transpose T flow
    (fun ψ => (dT ψ).vector) LocalTestPair.transpose_vector_zero hcov hdiff φ
  rw [hz, inner_zero_left, zero_re]

#print axioms LocalTestPair.transpose_vector_zero
#print axioms covariant_variation_weak


end Graviton.SchwartzFourier
