import HyperbolicMoments
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open Real MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace CurvedKP.Planes.Hyperbolic

/-- Every level of a hyperbolic distance reading has zero intrinsic area. -/
theorem lorentz_atom (p : H) (c : ℝ) : area {x | lorentz p x = c} = 0 := by
  apply withDensity_absolutelyContinuous volume density
  let K := {x | lorentz p x=c}
  have mk : MeasurableSet K := (isClosed_eq (by unfold lorentz pairing; fun_prop) continuous_const).measurableSet
  obtain ⟨R,hR⟩ := Coordinates.align_first p
  let G := (Coordinates.split 1).symm
  let F := G.trans R.symm.toMeasurableEquiv
  have mp : MeasurePreserving F := R.symm.measurePreserving.comp (Coordinates.split_preserving 1).symm
  change volume K = 0
  rw [←mp.measure_preimage mk.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_apply_symm (mp.measurable mk)]
  rw [←lintegral_zero (μ:=(volume : Measure (Coordinates.E 1)))]
  apply lintegral_congr
  intro y
  let q : Polynomial ℝ := Polynomial.X^2 - Polynomial.C (2*c*‖p‖)*Polynomial.X +
    Polynomial.C ((timeCoord p)^2*(1+‖y‖^2)-c^2)
  have nq : q ≠ 0 := by
    intro eq
    have bad := congrArg (fun f : Polynomial ℝ => f.coeff 2) eq
    simp only [q,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_C_mul,Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_zero] at bad
    norm_num at bad
  apply Set.Finite.measure_zero
  apply (Polynomial.finite_setOf_isRoot nq).subset
  intro x hx
  have e := (Coordinates.split 1).apply_symm_apply (x,y)
  have e₁ : (G (x,y)) 0 = x := congrArg Prod.fst e
  have e₂ : Coordinates.tail (G (x,y)) = y := congrArg Prod.snd e
  have nx : ‖F (x,y)‖^2 = x^2+‖y‖^2 := by
    change ‖R.symm (G (x,y))‖^2 = _
    rw [R.symm.norm_map,Coordinates.norm_sq_head_tail,e₁,e₂]
  have ip : inner p (F (x,y)) = ‖p‖*x := by
    change inner p (R.symm (G (x,y))) = _
    rw [←R.inner_map_map,R.apply_symm_apply,hR,EuclideanSpace.inner_single_left,e₁]
    rfl
  change timeCoord p * timeCoord (F (x,y)) - inner p (F (x,y)) = c at hx
  rw [ip] at hx
  have p2 : timeCoord p ^2 = 1+‖p‖^2 := sq_sqrt (by positivity)
  have x2 : timeCoord (F (x,y))^2 = 1+x^2+‖y‖^2 := by
    rw [timeCoord,sq_sqrt (by positivity),nx]; ring
  have sq := congrArg (·^2) (show timeCoord p*timeCoord (F (x,y)) = c+‖p‖*x by linarith)
  change (timeCoord p*timeCoord (F (x,y)))^2 = (c+‖p‖*x)^2 at sq
  rw [mul_pow,x2,p2] at sq
  change q.eval x = 0
  simp only [q,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,p2]
  linarith

theorem sample_integrable (p : H) : Integrable (fun x => exp (-lorentz p x)) area := by
  by_contra h
  have e := hyperboloid_laplace (timeCoord p) p (norm_lt_timeCoord p)
  change (∫ x, exp (-lorentz p x) ∂area) = _ at e
  rw [integral_undef h] at e
  have m : mass (timeCoord p) p = 1 := by
    simp only [mass,timeCoord,sq_sqrt (by positivity : 0≤1+‖p‖^2),add_sub_cancel_right,sqrt_one]
  rw [m] at e
  linarith [show 0 < 2*π*(exp (-1)/1) by positivity]

#print axioms lorentz_atom
#print axioms sample_integrable
end CurvedKP.Planes.Hyperbolic
