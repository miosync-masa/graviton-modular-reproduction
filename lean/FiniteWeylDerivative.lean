import FiniteWeylTranspose

/-! Differentiate the geometric finite action along its actual orbit. -/
noncomputable section
open Complex Graviton.Axis Graviton.CurvaturePairing
namespace Graviton.SchwartzFourier

def fieldSpinDerivative (R : ℝ) (w : SpacetimeFrequency) (Z : Tensor ℂ) (i j : Axis) : ℂ :=
  sum3 (fun a => spinVelocity R (eventCoords w) i a * Z a j) +
    sum3 (fun b => Z i b * spinVelocity R (eventCoords w) j b)

theorem chartFiniteField_hasDerivAt_zero {R : ℝ}
    (W : ChartField) (w : SpacetimeFrequency) (D : Tensor ℂ)
    (hD : ∀ a b, HasDerivAt (fun s => W (chartFinite R s w) a b) (D a b) 0)
    (i j : Axis) :
    HasDerivAt (fun s => chartFiniteField R s W w i j)
      (3*((-(eventCoords w).1/R : ℝ) : ℂ) * W w i j +
        (D i j + fieldSpinDerivative R w (W w) i j)) 0 := by
  have hΩr := diamondScale_hasDerivAt_zero R (eventCoords w)
  have hΩ : HasDerivAt (fun s => (chartScale R s w : ℂ))
      ((-(eventCoords w).1/R : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hΩr
  have h (a b : Axis) := ((finiteSpin_hasDerivAt_zero R (eventCoords w) i a).mul (hD a b)).mul
    (finiteSpin_hasDerivAt_zero R (eventCoords w) j b)
  have hsum := (((h x x).add (h x y)).add (h x z)).add
    ((((h y x).add (h y y)).add (h y z))) |>.add
    (((h z x).add (h z y)).add (h z z))
  have hscale : chartScale R 0 w = 1 := by simp [chartScale, diamondScale, diamondDen]
  convert (hΩ.pow 3).mul hsum using 1
  cases i <;> cases j <;>
    simp [finiteSpin_zero, chartFinite_zero, hscale, delta, sum3, fieldSpinDerivative] <;> ring

private def derivativeEventToChart : Graviton.ConformalVariation.Event →L[ℝ] SpacetimeFrequency :=
  LinearMap.toContinuousLinearMap {
    toFun := eventToChart
    map_add' := fun _ _ => Prod.ext rfl (by ext a; rfl)
    map_smul' := fun _ _ => Prod.ext rfl (by ext a; rfl) }

theorem chartFinite_parameter_derivative (R : ℝ) (hR : R ≠ 0) (w : SpacetimeFrequency) :
    HasDerivAt (fun s => chartFinite R s w)
      (eventToChart (diamondVelocity R (eventCoords w))) 0 :=
  derivativeEventToChart.hasFDerivAt.comp_hasDerivAt 0
    (diamondFinite_hasDerivAt_zero R hR (eventCoords w))

theorem chartFiniteField_fderiv_along_velocity {R : ℝ} (hR : R ≠ 0)
    (W : ChartField) (w : SpacetimeFrequency) (hW : ∀ a b, DifferentiableAt ℝ (fun u => W u a b) w)
    (i j : Axis) :
    HasDerivAt (fun s => chartFiniteField R s W w i j)
      (3*((-(eventCoords w).1/R : ℝ) : ℂ) * W w i j +
        (fderiv ℝ (fun u => W u i j) w (eventToChart (diamondVelocity R (eventCoords w))) +
          fieldSpinDerivative R w (W w) i j)) 0 := by
  apply chartFiniteField_hasDerivAt_zero (D := fun a b =>
    fderiv ℝ (fun u => W u a b) w (eventToChart (diamondVelocity R (eventCoords w))))
  intro a b
  have hd := chartFinite_parameter_derivative R hR w
  have hw := (hW a b).hasFDerivAt
  have hw0 : HasFDerivAt (fun u => W u a b) (fderiv ℝ (fun u => W u a b) w)
      (chartFinite R 0 w) := by simpa only [chartFinite_zero] using hw
  exact hw0.comp_hasDerivAt (0 : ℝ) hd

#print axioms chartFiniteField_fderiv_along_velocity
end Graviton.SchwartzFourier
