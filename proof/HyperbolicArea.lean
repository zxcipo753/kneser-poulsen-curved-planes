import PlaneCoordinates
import HyperbolicKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Real MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace CurvedKP.Planes.Hyperbolic
/-- Global spatial coordinates on the future unit hyperboloid. -/
abbrev H := Coordinates.E 2
def timeCoord (x : H) := sqrt (1+‖x‖^2)
def pairing (a : ℝ) (b x : H) := a*timeCoord x - inner b x
def mass (a : ℝ) (b : H) := sqrt (a^2-‖b‖^2)
def density (x : H) := ENNReal.ofReal (timeCoord x)⁻¹
def area : Measure H := volume.withDensity density

@[fun_prop] private theorem time_cont : Continuous timeCoord := by unfold timeCoord; fun_prop
private theorem time_pos (x : H) : 0<timeCoord x := by unfold timeCoord; positivity
private theorem norm_lt_time (x : H) : ‖x‖ < timeCoord x := by
  unfold timeCoord
  rw [Real.lt_sqrt (norm_nonneg _)]
  linarith
private theorem time_sq (x : H) : (timeCoord x)^2 = 1+‖x‖^2 := Real.sq_sqrt (by positivity)
private theorem area_integral (f : H → ℝ) :
    (∫ x, f x ∂area) = ∫ x, (timeCoord x)⁻¹*f x := by
  rw [area,integral_withDensity_eq_integral_toReal_smul (f:=density)
    ((time_cont.measurable.inv).ennreal_ofReal) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [density,ENNReal.toReal_ofReal (inv_nonneg.mpr (time_pos _).le),smul_eq_mul]

private theorem rest_radial (u : ℝ) (hu : 0<u) :
    (∫ r in Ioi (0:ℝ), r * ((sqrt (1+r^2))⁻¹ * exp (-u*sqrt (1+r^2)))) = exp (-u)/u := by
  let f := fun r : ℝ => sqrt (1+r^2)
  have pos (r : ℝ) : 0<f r := by dsimp [f]; positivity
  have d (r : ℝ) : HasDerivAt f (r/f r) r := by
    convert ((((hasDerivAt_id r).pow 2).const_add 1).sqrt (by positivity : 1+r^2≠0)) using 1
    dsimp [f]; ring
  have image : f '' Ioi (0:ℝ) = Ioi 1 := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      change 1 < sqrt (1+r^2)
      rw [Real.lt_sqrt (by norm_num : (0:ℝ)≤1)]
      nlinarith [sq_pos_of_pos (show 0<r from hr)]
    · intro hs
      have h : 0<s^2-1 := by nlinarith [show 1<s from hs,sq_nonneg (s-1)]
      refine ⟨sqrt (s^2-1),sqrt_pos.mpr h,?_⟩
      simp [f,Real.sq_sqrt h.le,Real.sqrt_sq (show 0≤s by linarith [show 1<s from hs])]
  have inj : InjOn f (Ioi (0:ℝ)) := by
    intro x hx y hy e
    have e' := congrArg (·^2) e
    simp only [f,sq_sqrt (by positivity : 0≤1+x^2),sq_sqrt (by positivity : 0≤1+y^2),add_right_inj] at e'
    exact (sq_eq_sq₀ hx.le hy.le).mp e'
  have ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ => (d r).hasDerivWithinAt) inj (fun y : ℝ => exp (-u*y))
  rw [image,integral_exp_mul_Ioi (neg_lt_zero.mpr hu)] at ch
  calc
    _ = ∫ r in Ioi (0:ℝ), |r/f r| • exp (-u*f r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      change r * ((f r)⁻¹ * exp (-u*f r)) = |r/f r| • exp (-u*f r)
      rw [abs_of_nonneg (div_nonneg hr.le (pos r).le),smul_eq_mul,div_eq_mul_inv]; ring
    _ = _ := by rw [←ch]; simp

private theorem rest (u : ℝ) (hu : 0<u) :
    (∫ x : H, (timeCoord x)⁻¹*exp (-u*timeCoord x)) = 2*π*(exp (-u)/u) := by
  rw [show (fun x : H => (timeCoord x)⁻¹*exp (-u*timeCoord x)) =
    fun x : H => (fun r : ℝ => (sqrt (1+r^2))⁻¹*exp (-u*sqrt (1+r^2))) ‖x‖ from rfl,
    integral_fun_norm_addHaar (volume : Measure H) (fun r : ℝ => (sqrt (1+r^2))⁻¹*exp (-u*sqrt (1+r^2)))]
  simp only [finrank_euclideanSpace_fin,show 2-1=1 from rfl,pow_one,smul_eq_mul,
    measureReal_def,EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal pi_pos.le,rest_radial u hu]
  ring

private def integrand (a : ℝ) (b x : H) := (timeCoord x)⁻¹ * exp (-(pairing a b x))

private theorem integrable_integrand (a : ℝ) (b : H) (h : ‖b‖ < a) : Integrable (integrand a b) := by
  have pos := sub_pos.mpr h
  have rad : Integrable (fun x : H => (timeCoord x)⁻¹ * exp (-(a-‖b‖)*timeCoord x)) := by
    by_contra he
    have e := rest (a-‖b‖) pos
    rw [integral_undef he] at e
    linarith [show 0 < 2*π*(exp (-(a-‖b‖))/(a-‖b‖)) by positivity]
  apply rad.mono' (by unfold integrand pairing; apply Continuous.aestronglyMeasurable
                      exact (time_cont.inv₀ (fun x => (time_pos x).ne')).mul (by fun_prop))
  apply ae_of_all
  intro x
  have hb := (real_inner_le_norm b x).trans (mul_le_mul_of_nonneg_left (norm_lt_time x).le (norm_nonneg b))
  have nn := (time_pos x).le
  simp only [integrand,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr nn) (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr nn)
  apply exp_le_exp.mpr
  change -(a*timeCoord x - inner b x) ≤ -(a-‖b‖)*timeCoord x
  linarith

private theorem fermi_slice (h : ℝ) (hh : 0<h) (g : ℝ → ℝ) :
    (∫ x, (sqrt (h^2+x^2))⁻¹ * g x) = ∫ r, g (h*sinh r) := by
  let F := fun r : ℝ => h*sinh r
  have sur : Function.Surjective F := fun x => ⟨arsinh (x/h), by simp [F,sinh_arsinh]; field_simp⟩
  have inj : Function.Injective F := fun x y e => sinh_injective (mul_left_cancel₀ hh.ne' e)
  have ch := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => ((Real.hasDerivAt_sinh r).const_mul h).hasDerivWithinAt) inj.injOn
    (fun x : ℝ => (sqrt (h^2+x^2))⁻¹*g x)
  rw [image_univ,sur.range_eq,Measure.restrict_univ] at ch
  rw [ch]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  have hr := cosh_pos r
  have e : sqrt (h^2+(h*sinh r)^2) = h*cosh r := by
    rw [←Real.sqrt_sq (mul_pos hh hr).le]
    congr 1
    nlinarith [show (h*cosh r)^2 = h^2*(1+sinh r^2) by rw [mul_pow,cosh_sq']]
  change |h*cosh r| • ((sqrt (h^2+(h*sinh r)^2))⁻¹*g (h*sinh r)) = _
  rw [e,abs_of_pos (mul_pos hh hr),smul_eq_mul,←mul_assoc,mul_inv_cancel₀ (mul_pos hh hr).ne',one_mul]

private theorem aligned_slice (a b u h : ℝ) (ha : 0<a) (hu : 0<u) (hh : 0<h)
    (sq : a^2 = u^2+b^2) :
    (∫ x, (sqrt (h^2+x^2))⁻¹ * exp (-(a*sqrt (h^2+x^2)-b*x))) =
      ∫ x, (sqrt (h^2+x^2))⁻¹ * exp (-u*sqrt (h^2+x^2)) := by
  rw [fermi_slice h hh,fermi_slice h hh]
  let k := arsinh (b/u)
  have sk : sinh k = b/u := sinh_arsinh _
  have ck : cosh k = a/u := by
    rw [show k=arsinh (b/u) from rfl,cosh_arsinh,Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg ha.le hu.le)]
    field_simp; nlinarith
  have root (r : ℝ) : sqrt (h^2+(h*sinh r)^2) = h*cosh r := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg hh.le (cosh_pos _).le),mul_pow,mul_pow,cosh_sq']
    ring
  have formula (r : ℝ) : -(a*sqrt (h^2+(h*sinh r)^2)-b*(h*sinh r)) = -u*(h*cosh (r-k)) := by
    rw [root,cosh_sub,sk,ck]; field_simp; ring
  simp_rw [formula,root]
  simpa only [sub_eq_add_neg] using
    (integral_add_right_eq_self (fun r : ℝ => exp (-u*(h*cosh r))) (-k))

/-- Laplace transform of the intrinsic hyperboloid area for every future timelike covector. -/
theorem hyperboloid_laplace (a : ℝ) (b : H) (hab : ‖b‖ < a) :
    (∫ x, exp (-pairing a b x) ∂area) = 2*π*(exp (-mass a b)/mass a b) := by
  let u := mass a b
  have ha := (norm_nonneg b).trans_lt hab
  have hsq : 0<a^2-‖b‖^2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg b) ha.le).mpr hab)
  have hu : 0<u := sqrt_pos.mpr hsq
  have sq : a^2 = u^2+‖b‖^2 := by dsimp [u,mass]; rw [sq_sqrt hsq.le]; ring
  rw [area_integral,←rest u hu]
  obtain ⟨R,hR⟩ := Coordinates.align_first b
  let G := (Coordinates.split 1).symm
  let F := G.trans R.symm.toMeasurableEquiv
  have mp : MeasurePreserving F := R.symm.measurePreserving.comp (Coordinates.split_preserving 1).symm
  have coords (x : ℝ) (y : Coordinates.E 1) : timeCoord (F (x,y)) = sqrt ((sqrt (1+‖y‖^2))^2+x^2) ∧
      inner b (F (x,y)) = ‖b‖*x := by
    have e := (Coordinates.split 1).apply_symm_apply (x,y)
    have e₁ : (G (x,y)) 0 = x := congrArg Prod.fst e
    have e₂ : Coordinates.tail (G (x,y)) = y := congrArg Prod.snd e
    constructor
    · change sqrt (1+‖R.symm (G (x,y))‖^2) = _
      rw [R.symm.norm_map,Coordinates.norm_sq_head_tail,e₁,e₂,sq_sqrt (by positivity)]
      congr 1; ring
    · change inner b (R.symm (G (x,y))) = _
      rw [←R.inner_map_map,R.apply_symm_apply,hR,EuclideanSpace.inner_single_left,e₁]
      rfl
  let f := integrand a b
  let g := integrand u 0
  have eqg (x : H) : g x = (timeCoord x)⁻¹ * exp (-u*timeCoord x) := by simp [g,integrand,pairing,neg_mul]
  change (∫ x, f x) = _
  simp_rw [←eqg]
  rw [←mp.integral_comp F.measurableEmbedding f,←mp.integral_comp F.measurableEmbedding g,
    Measure.volume_eq_prod]
  change (∫ x, (f ∘ F) x ∂volume.prod volume) = ∫ x, (g ∘ F) x ∂volume.prod volume
  rw [integral_prod_symm _ ((mp.integrable_comp_emb F.measurableEmbedding).mpr (integrable_integrand a b hab)),
    integral_prod_symm _ ((mp.integrable_comp_emb F.measurableEmbedding).mpr (integrable_integrand u 0 (by simpa using hu)))]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [f,integrand,pairing,eqg,(coords _ _).1,(coords _ _).2,Function.comp_apply]
  simp only [inner_zero_left,sub_zero,←neg_mul]
  exact aligned_slice a ‖b‖ u (sqrt (1+‖y‖^2)) ha hu (sqrt_pos.mpr (by positivity)) sq

#print axioms hyperboloid_laplace
end CurvedKP.Planes.Hyperbolic
