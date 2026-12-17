import DiamondFiniteFlow

/-! Finite radial-boost mixing in the self-dual E+iB basis.
This is a Cartesian spin matrix; it does not divide by the radius. -/

noncomputable section
open scoped ComplexConjugate
open Complex Graviton.Axis Graviton.CurvatureEnergy Graviton.LocalEnergy
open Graviton.ConformalVariation

namespace Graviton.SchwartzFourier

set_option maxHeartbeats 1200000

def boostCross (v : Vec ℂ) (i j : Axis) : ℂ :=
  sum3 (fun a => eps i a j * v a)

def spinDen (a : ℂ) (v : Vec ℂ) : ℂ :=
  a^2 - sum3 (fun i => v i ^ 2)

def spinEven (a : ℂ) (v : Vec ℂ) (i j : Axis) : ℂ :=
  ((a^2 + sum3 (fun k => v k ^ 2))*delta i j - 2*v i*v j)

def spinOdd (a : ℂ) (v : Vec ℂ) (i j : Axis) : ℂ :=
  2*a*boostCross v i j

def spinNumerator (a : ℂ) (v : Vec ℂ) (i j : Axis) : ℂ :=
  spinEven a v i j + I * spinOdd a v i j

def radialSpin (a : ℂ) (v : Vec ℂ) (i j : Axis) : ℂ :=
  spinNumerator a v i j / spinDen a v

private theorem spinNumerator_orthogonal (a : ℂ) (v : Vec ℂ) (i j : Axis) :
    sum3 (fun k => spinNumerator a v k i * spinNumerator a v k j) =
      spinDen a v ^ 2 * delta i j := by
  have hI : I^2 = -1 := Complex.I_sq
  cases i <;> cases j <;>
    simp [sum3, spinNumerator, spinEven, spinOdd, spinDen, boostCross, eps, delta] <;>
    ring_nf <;> simp [hI] <;> ring

theorem radialSpin_orthogonal (a : ℂ) (v : Vec ℂ) (h : spinDen a v ≠ 0)
    (i j : Axis) :
    sum3 (fun k => radialSpin a v k i * radialSpin a v k j) = delta i j := by
  have hh (k : Axis) :
      radialSpin a v k i * radialSpin a v k j =
        (spinNumerator a v k i * spinNumerator a v k j) / spinDen a v ^ 2 := by
    simp only [radialSpin, pow_two, div_mul_div_comm]
  simp_rw [hh]
  simp only [sum3, ← add_div]
  change (sum3 (fun k => spinNumerator a v k i * spinNumerator a v k j)) / spinDen a v ^ 2 = _
  rw [spinNumerator_orthogonal, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]

def spinTensor (L Z : Tensor ℂ) (i j : Axis) : ℂ :=
  sum3 (fun a => sum3 (fun b => L i a * Z a b * L j b))

theorem spinTensor_symmetric (L Z : Tensor ℂ) (hZ : ∀ i j, Z i j = Z j i)
    (i j : Axis) : spinTensor L Z i j = spinTensor L Z j i := by
  simp only [spinTensor, sum3, hZ y x, hZ z x, hZ z y]
  ring

theorem spinTensor_trace (a : ℂ) (v : Vec ℂ) (h : spinDen a v ≠ 0) (Z : Tensor ℂ) :
    tr (spinTensor (radialSpin a v) Z) = tr Z := by
  have hh : tr (spinTensor (radialSpin a v) Z) =
      sum3 (fun i => sum3 (fun j =>
        (sum3 (fun k => radialSpin a v k i * radialSpin a v k j)) * Z i j)) := by
    simp only [spinTensor, tr, sum3]
    ring
  rw [hh]
  simp_rw [radialSpin_orthogonal _ _ h]
  simp [sum3, tr, delta]

def finiteSpin (R s : ℝ) (q : Event) : Tensor ℂ :=
  radialSpin ((1 + flowParameter s*q.1/R : ℝ) : ℂ)
    (fun i => ((flowParameter s*q.2 i/R : ℝ) : ℂ))

theorem spinDen_finite (R s : ℝ) (q : Event) :
    spinDen ((1 + flowParameter s*q.1/R : ℝ) : ℂ)
      (fun i => ((flowParameter s*q.2 i/R : ℝ) : ℂ)) =
      (diamondDen R (flowParameter s) q : ℂ) := by
  simp only [spinDen, diamondDen, sqLength, sum3]
  push_cast
  ring

theorem finiteSpin_orthogonal {R : ℝ} (hR : 0 < R) {q : Event} (hq : q ∈ diamond R)
    (s : ℝ) (i j : Axis) :
    sum3 (fun k => finiteSpin R s q k i * finiteSpin R s q k j) = delta i j := by
  apply radialSpin_orthogonal
  rw [spinDen_finite]
  exact Complex.ofReal_ne_zero.mpr (diamondDen_positive hR (flowParameter_abs_lt_one s) hq).ne'

@[simp] theorem finiteSpin_zero (R : ℝ) (q : Event) (i j : Axis) :
    finiteSpin R 0 q i j = delta i j := by
  simp [finiteSpin, radialSpin, spinNumerator, spinDen, spinEven, spinOdd, boostCross, sum3]

def selfDual (E B : Tensor ℝ) : Tensor ℂ := fun i j => E i j + I * B i j

/-- Finite E/B mixing at an event before field transport and the
scalar conformal weight. -/
def finiteEB (R s : ℝ) (q : Event) (E B : Tensor ℝ) : Tensor ℝ × Tensor ℝ :=
  let Z := spinTensor (finiteSpin R s q) (selfDual E B)
  (fun i j => (Z i j).re, fun i j => (Z i j).im)

#print axioms finiteSpin_orthogonal
#print axioms spinTensor_trace


private def rapidA (R : ℝ) (q : Event) (s : ℝ) : ℂ :=
  ((1 + flowParameter s*q.1/R : ℝ) : ℂ)
private def rapidV (R : ℝ) (q : Event) (s : ℝ) (i : Axis) : ℂ :=
  ((flowParameter s*q.2 i/R : ℝ) : ℂ)

def spinVelocity (R : ℝ) (q : Event) (i j : Axis) : ℂ :=
  I * boostCross (fun a => ((q.2 a/R : ℝ) : ℂ)) i j

private theorem rapidA_derivative (R : ℝ) (q : Event) :
    HasDerivAt (rapidA R q) ((q.1/(2*R) : ℝ) : ℂ) 0 := by
  have h := (((flowParameter_hasDerivAt_zero.mul_const q.1).div_const R).const_add 1)
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h using 1
  simp only [Complex.ofRealCLM_apply]
  push_cast
  ring

private theorem rapidV_derivative (R : ℝ) (q : Event) (i : Axis) :
    HasDerivAt (fun s => rapidV R q s i) ((q.2 i/(2*R) : ℝ) : ℂ) 0 := by
  have h := (flowParameter_hasDerivAt_zero.mul_const (q.2 i)).div_const R
  convert Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h using 1
  simp only [Complex.ofRealCLM_apply]
  push_cast
  ring

private theorem rapidV_sq_sum_derivative (R : ℝ) (q : Event) :
    HasDerivAt (fun s => sum3 (fun i => rapidV R q s i ^ 2)) 0 0 := by
  have h (i : Axis) : HasDerivAt (fun s => rapidV R q s i ^ 2) (0 : ℂ) 0 := by
    simpa [rapidV] using (rapidV_derivative R q i).fun_pow 2
  simpa only [sum3, zero_add] using ((h x).add (h y)).add (h z)

private theorem cross_derivative (R : ℝ) (q : Event) (i j : Axis) :
    HasDerivAt (fun s => boostCross (rapidV R q s) i j)
      (boostCross (fun a => ((q.2 a/(2*R) : ℝ) : ℂ)) i j) 0 := by
  have h (a : Axis) := (rapidV_derivative R q a).const_mul (eps i a j : ℂ)
  exact ((h x).add (h y)).add (h z)

theorem finiteSpin_hasDerivAt_zero (R : ℝ) (q : Event) (i j : Axis) :
    HasDerivAt (fun s => finiteSpin R s q i j) (spinVelocity R q i j) 0 := by
  have ha := rapidA_derivative R q
  have hv := rapidV_derivative R q
  have hsq := rapidV_sq_sum_derivative R q
  have hden := (ha.fun_pow 2).sub hsq
  have he := (((ha.fun_pow 2).add hsq).mul_const (delta i j : ℂ)).sub
    (((hv i).const_mul 2).fun_mul (hv j))
  have ho := (ha.const_mul 2).fun_mul (cross_derivative R q i j)
  have hn := he.add (ho.const_mul I)
  have hh := hn.fun_div hden (by simp [rapidA, rapidV, sum3])
  convert hh using 1
  simp [rapidA, rapidV, boostCross, spinVelocity, sum3]
  ring

private theorem spinTensor_delta (Z : Tensor ℂ) (i j : Axis) :
    spinTensor (fun a b => delta a b) Z i j = Z i j := by
  cases i <;> cases j <;> simp [spinTensor, sum3, delta]

private theorem spinTensor_derivative (R : ℝ) (q : Event) (Z : Tensor ℂ) (i j : Axis) :
    HasDerivAt (fun s => spinTensor (finiteSpin R s q) Z i j)
      (sum3 (fun a => sum3 (fun b =>
        spinVelocity R q i a * Z a b * delta j b +
          delta i a * Z a b * spinVelocity R q j b))) 0 := by
  have h (a b : Axis) :=
    ((finiteSpin_hasDerivAt_zero R q i a).mul_const (Z a b)).fun_mul
      (finiteSpin_hasDerivAt_zero R q j b)
  simp only [finiteSpin_zero] at h
  simpa only [spinTensor, sum3] using
    (((h x x).add (h x y)).add (h x z)).add
      (((h y x).add (h y y)).add (h y z)) |>.add
      (((h z x).add (h z y)).add (h z z))

/-- The identity derivative of the finite E/B boost has the same signs
as the geometric slice formula, with a = −x/R. -/
theorem finiteEB_hasDerivAt_zero (R : ℝ) (q : Event) (E B : Tensor ℝ)
    (he : ∀ i j, E i j = E j i) (hb : ∀ i j, B i j = B j i) (i j : Axis) :
    HasDerivAt (fun s => (finiteEB R s q E B).1 i j)
      (boost (fun a => -q.2 a/R) B i j) 0 ∧
    HasDerivAt (fun s => (finiteEB R s q E B).2 i j)
      (-boost (fun a => -q.2 a/R) E i j) 0 := by
  have h := spinTensor_derivative R q (selfDual E B) i j
  constructor
  · convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h using 1
    cases i <;> cases j <;> simp [spinVelocity, boostCross, boost, cross, sum3, delta, eps,
      selfDual, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      he y x, he z x, he z y, hb y x, hb z x, hb z y] <;> ring
  · convert Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h using 1
    cases i <;> cases j <;> simp [spinVelocity, boostCross, boost, cross, sum3, delta, eps,
      selfDual, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      he y x, he z x, he z y, hb y x, hb z x, hb z y] <;> ring

#print axioms finiteEB_hasDerivAt_zero


/-- The finite tensor transpose is the same congruence with the
spatial spin matrix transposed. This is bilinear, not Hermitian. -/
theorem spinTensor_bilinear_transpose (L P Z : Tensor ℂ) :
    cContract P (spinTensor L Z) = cContract (spinTensor (fun i j => L j i) P) Z := by
  simp only [cContract, spinTensor, sum3]
  ring

/-- Hermitian form of the transpose, for representing the real E/B
test pairing by the real part of the complex inner product. -/
theorem spinTensor_hermitian_transpose (L P Z : Tensor ℂ) :
    tensorInner P (spinTensor L Z) =
      tensorInner (spinTensor (fun i j => conj (L j i)) P) Z := by
  calc
    _ = cContract (fun i j => conj (P i j)) (spinTensor L Z) := rfl
    _ = cContract (spinTensor (fun i j => L j i) (fun i j => conj (P i j))) Z :=
      spinTensor_bilinear_transpose _ _ _
    _ = _ := by simp [cContract, tensorInner, spinTensor, sum3, map_add, map_mul]

theorem finiteEB_preserves_symmetry (R s : ℝ) (q : Event) (E B : Tensor ℝ)
    (he : ∀ i j, E i j = E j i) (hb : ∀ i j, B i j = B j i) (i j : Axis) :
    (finiteEB R s q E B).1 i j = (finiteEB R s q E B).1 j i ∧
      (finiteEB R s q E B).2 i j = (finiteEB R s q E B).2 j i := by
  have hZ (i j : Axis) : selfDual E B i j = selfDual E B j i := by simp [selfDual, he i j, hb i j]
  have hh := spinTensor_symmetric (finiteSpin R s q) _ hZ i j
  exact ⟨congrArg Complex.re hh, congrArg Complex.im hh⟩

#print axioms spinTensor_hermitian_transpose
#print axioms finiteEB_preserves_symmetry

end Graviton.SchwartzFourier
