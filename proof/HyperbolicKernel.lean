import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

noncomputable section
open Real Set MeasureTheory
namespace CurvedKP.Planes

/-- The positive divided-difference identity underlying the two-dimensional
Lorentz surface comparison. The identity also holds on its removable diagonal. -/
theorem plane_kernel_identity (u v : ℝ) (hu : 0<u) (hv : 0<v) :
    exp (-u)/u-exp (-v)/v =
    (v^2-u^2)/(2*u*v) *
      ((∫ t in (0:ℝ)..1, exp ((u-v)*t-u)) +
       ∫ t in Ioi (0:ℝ), (exp (-u)+exp (-v))*exp (-(u+v)*t)) := by
  have line : (u-v)*(∫ t in (0:ℝ)..1, exp ((u-v)*t-u)) = exp (-v)-exp (-u) := by
    have eq := intervalIntegral.mul_integral_comp_mul_add (a:=0) (b:=1) (f:=exp) (u-v) (-u)
    rw [integral_exp, mul_zero,zero_add,mul_one,show u-v+ -u = -v by ring] at eq
    simpa only [sub_eq_add_neg] using eq
  have tail : (∫ t in Ioi (0:ℝ), (exp (-u)+exp (-v))*exp (-(u+v)*t)) =
      (exp (-u)+exp (-v))/(u+v) := by
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(u+v)<0)]
    simp only [mul_zero, exp_zero,neg_div_neg_eq,mul_one_div]
  rw [tail]
  have pos : u+v ≠ 0 := by positivity
  by_cases eq : u=v
  · subst v
    simp
  · have hn := sub_ne_zero.mpr eq
    have mid := (eq_div_iff hn).mpr ((mul_comm _ _).trans line)
    rw [mid]
    field_simp [hu.ne',hv.ne',pos,hn]
    ring

#print axioms plane_kernel_identity
end CurvedKP.Planes
