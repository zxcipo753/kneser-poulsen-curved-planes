import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
open Real Set MeasureTheory

namespace CurvedKP.SphereTwo

/-- The continuous extension of sinh (u t) / u at u = 0. -/
def radial (u t : ℝ) : ℝ := if u = 0 then t else sinh (u*t)/u

private theorem radial_deriv (u t : ℝ) :
    HasDerivAt (radial u) (cosh (u*t)) t := by
  change HasDerivAt (fun s : ℝ => if u=0 then s else sinh (u*s)/u) _ t
  by_cases h : u = 0
  · subst u
    simpa using hasDerivAt_id t
  · simp only [if_neg h]
    convert (((hasDerivAt_id t).const_mul u).sinh.div_const u) using 1
    simp [h]

private theorem cosh_deriv (u t : ℝ) :
    HasDerivAt (fun s => cosh (u*s)) (u^2*radial u t) t := by
  convert ((hasDerivAt_id t).const_mul u).cosh using 1
  by_cases h : u = 0
  · simp [h, radial]
  · simp [radial,h]; field_simp; ring

private theorem at_zero (u : ℝ) : radial u 0 = 0 := by simp [radial]

/-- The difference of the two sphere transforms as a signed positive-kernel
integral. The identity includes both zero frequencies and coincident frequencies. -/
theorem sphere_two_kernel (u v : ℝ) :
    radial u 1 - radial v 1 =
      ∫ t in (0:ℝ)..1, (u^2-v^2) * (radial u t * radial v (1-t)) := by
  let W := fun t : ℝ => cosh (u*t)*radial v (1-t) + radial u t*cosh (v*(1-t))
  have der (t : ℝ) : HasDerivAt W
      ((u^2-v^2)*(radial u t*radial v (1-t))) t := by
    have rev := (hasDerivAt_id t).const_sub 1
    have h := ((cosh_deriv u t).mul ((radial_deriv v (1-t)).comp t rev)).add
      ((radial_deriv u t).mul ((cosh_deriv v (1-t)).comp t rev))
    convert h using 1
    dsimp [W, Function.comp_def]
    ring
  have rc (w : ℝ) : Continuous (radial w) := continuous_iff_continuousAt.mpr
    (fun t => (radial_deriv w t).continuousAt)
  have c : Continuous (fun t : ℝ => (u^2-v^2)*(radial u t*radial v (1-t))) :=
    continuous_const.mul ((rc u).mul ((rc v).comp (continuous_const.sub continuous_id)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) (c.intervalIntegrable 0 1)]
  simp [W, at_zero]

#print axioms sphere_two_kernel
end CurvedKP.SphereTwo
