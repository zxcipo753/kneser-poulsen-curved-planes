import HyperbolicKernel

noncomputable section
open Real MeasureTheory Set
namespace CurvedKP.Planes

/-- The quotient away from the removable diagonal; the denominator-cleared
identity in HyperbolicKernel also holds at coincident frequencies. -/
theorem hyperbolic_divided_difference {u w : ℝ} (hu : 0<u) (hw : 0<w) (hne : u≠w) :
    (exp (-u)/u-exp (-w)/w)/(w^2-u^2) =
    (1/(2*u*w))*((∫ t in (0:ℝ)..1, exp (-(1-t)*u-t*w)) +
      ∫ t in Ioi (0:ℝ), exp (-(1+t)*u-t*w)+exp (-t*u-(1+t)*w)) := by
  have e (t : ℝ) : -(1-t)*u-t*w = (u-w)*t-u := by ring
  have f (t : ℝ) : exp (-(1+t)*u-t*w)+exp (-t*u-(1+t)*w) =
      (exp (-u)+exp (-w))*exp (-(u+w)*t) := by
    rw [add_mul (exp (-u)),←exp_add,←exp_add]
    congr 2 <;> ring
  simp_rw [e,f]
  rw [plane_kernel_identity u w hu hw]
  have h : w^2-u^2≠0 := sub_ne_zero.mpr (fun he => hne ((sq_eq_sq₀ hw.le hu.le).mp he).symm)
  field_simp
  ring

#print axioms hyperbolic_divided_difference
end CurvedKP.Planes
