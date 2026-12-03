import SphereTwoHeight
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Metric Set Filter
open scoped ENNReal Topology unitInterval BigOperators
namespace CurvedKP.Planes

def uniform : Measure Sky := ENNReal.ofReal ((4*π)⁻¹) • area
instance : IsProbabilityMeasure uniform where
  measure_univ := by
    have ar : area univ = ENNReal.ofReal (4*π) := by
      rw [←area_total,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [uniform,Measure.smul_apply, smul_eq_mul,ar]
    rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem spherical_mean (w : Space) :
    (∫ x : Sky, exp (inner w (x:Space)) ∂uniform) = SphereTwo.radial ‖w‖ 1 := by
  rw [uniform,integral_smul_measure,sphere_laplace,ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

abbrev Mixed := unitInterval × (Sky × Sky)
def mixedMeasure : Measure Mixed := volume.prod (uniform.prod uniform)
instance : IsProbabilityMeasure mixedMeasure := inferInstanceAs (IsProbabilityMeasure (volume.prod (uniform.prod uniform)))

variable {ι : Type*} [Fintype ι]
def reading (P : ι → Sky) (x : Sky) (i : ι) := height (P i) x
def blend (P Q : ι → Sky) (s : Mixed) (i : ι) :=
  (s.1:ℝ)*reading P s.2.1 i + (1-(s.1:ℝ))*reading Q s.2.2 i
def weight (s : Mixed) := (s.1:ℝ)*(1-(s.1:ℝ))
def gramDiff (P Q : ι → Sky) (i j : ι) := height (P i) (P j) - height (Q i) (Q j)
def frequency (a z : ι → ℝ) := ∑ i, a i * z i
def resultant (a : ι → ℝ) (P : ι → Sky) : Space := ∑ i, a i • (P i:Space)
def gramForm (a : ι → ℝ) (P Q : ι → Sky) := ∑ i, ∑ j, gramDiff P Q i j * a i * a j

omit [Fintype ι] in
@[fun_prop] theorem reading_cont (P : ι → Sky) : Continuous (reading P) :=
  continuous_pi (fun _ => continuous_const.inner continuous_subtype_val)
omit [Fintype ι] in
@[fun_prop] theorem blend_cont (P Q : ι → Sky) : Continuous (blend P Q) := by
  apply continuous_pi
  intro i
  unfold blend reading height
  fun_prop
@[fun_prop] theorem weight_cont : Continuous weight := by unfold weight; fun_prop

private theorem projection (a : ι → ℝ) (P : ι → Sky) (x : Sky) :
    frequency a (reading P x) = inner (resultant a P) (x:Space) := by
  simp only [frequency,resultant,reading,height,sum_inner,real_inner_smul_left]

private theorem square_diff (a : ι → ℝ) (P Q : ι → Sky) :
    ‖resultant a P‖^2-‖resultant a Q‖^2 = gramForm a P Q := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  simp only [resultant,sum_inner,inner_sum,real_inner_smul_right,real_inner_smul_left,gramForm,
    gramDiff,height,←Finset.sum_sub_distrib,sub_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (P j:Space) (P i:Space),real_inner_comm (Q j:Space) (Q i:Space)]
  ring

private theorem radial_scale (w : Space) {t : ℝ} (ht : 0≤t) :
    SphereTwo.radial ‖w‖ t = t * SphereTwo.radial ‖t • w‖ 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  by_cases hw : ‖w‖=0
  · simp [hw,SphereTwo.radial]
  by_cases hz : t=0
  · simp [hz,SphereTwo.radial,hw]
  simp [SphereTwo.radial,hw,hz,mul_comm ‖w‖ t]
  field_simp
  ring

private theorem blend_freq (P Q : ι → Sky) (a : ι → ℝ) (t : unitInterval) (x y : Sky) :
    frequency a (blend P Q (t,x,y)) =
      inner ((t:ℝ) • resultant a P) (x:Space) +
      inner ((1-(t:ℝ)) • resultant a Q) (y:Space) := by
  rw [real_inner_smul_left,real_inner_smul_left,←projection,←projection]
  simp only [frequency,blend,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The mixed-derivative comparison identity on exponential tests, for every real frequency. -/
theorem exponential_identity (P Q : ι → Sky) (a : ι → ℝ) :
    (∫ x, exp (frequency a (reading P x)) ∂uniform) -
      (∫ x, exp (frequency a (reading Q x)) ∂uniform) =
      ∫ s, weight s * gramForm a P Q * exp (frequency a (blend P Q s)) ∂mixedMeasure := by
  simp_rw [projection]
  rw [spherical_mean,spherical_mean,SphereTwo.sphere_two_kernel, square_diff]
  have ct : Continuous (fun s : Mixed => weight s * gramForm a P Q * exp (frequency a (blend P Q s))) := by
    unfold frequency
    fun_prop
  rw [mixedMeasure,integral_prod _ (ct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have atTime (t : unitInterval) :
      (∫ xy : Sky × Sky, weight (t,xy) * gramForm a P Q * exp (frequency a (blend P Q (t,xy))) ∂uniform.prod uniform) =
        gramForm a P Q * (SphereTwo.radial ‖resultant a P‖ (t:ℝ) * SphereTwo.radial ‖resultant a Q‖ (1-(t:ℝ))) := by
    have e (xy : Sky × Sky) := blend_freq P Q a t xy.1 xy.2
    simp only [Prod.mk.eta] at e
    simp only [weight,e,Real.exp_add,integral_const_mul,integral_prod_mul (fun x : Sky => exp (inner ((t:ℝ) • resultant a P) (x:Space)))
        (fun y : Sky => exp (inner ((1-(t:ℝ)) • resultant a Q) (y:Space))), spherical_mean,
      radial_scale _ t.2.1,radial_scale _ (sub_nonneg.mpr t.2.2)]
    ring
  simp_rw [atTime]
  rw [unitInterval.volume_def,integral_subtype_comap measurableSet_Icc (fun t : ℝ => gramForm a P Q * (SphereTwo.radial ‖resultant a P‖ t * SphereTwo.radial ‖resultant a Q‖ (1-t))),integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

#print axioms spherical_mean
#print axioms reading_cont
#print axioms blend_cont
#print axioms weight_cont
#print axioms exponential_identity
end CurvedKP.Planes
