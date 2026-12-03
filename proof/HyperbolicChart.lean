import HyperbolicArea
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open Real MeasureTheory Set Metric Complex UpperHalfPlane
open scoped UpperHalfPlane ENNReal Matrix Topology
namespace CurvedKP.Planes.Hyperbolic
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

def upperCoords (z : ℍ) : ℝ × ℝ := (z.re,z.im)
private theorem emb : MeasurableEmbedding upperCoords :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe.measurableEmbedding
private def U : Set (ℝ × ℝ) := {x | 0<x.2}
private theorem range_coords : range upperCoords = U := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩; exact z.im_pos
  · intro hx; exact ⟨UpperHalfPlane.mk ⟨x.1,x.2⟩ hx,Prod.ext rfl rfl⟩

/-- The Poincaré half-plane area dx dy / y² in its usual real and imaginary coordinates. -/
def upperArea : Measure ℍ :=
  (volume.withDensity (fun x : ℝ×ℝ => ENNReal.ofReal (x.2^2)⁻¹)).comap upperCoords

private def cart : H ≃ᵐ ℝ×ℝ := (EuclideanSpace.measurableEquiv (Fin 2)).trans (MeasurableEquiv.finTwoArrow)
private theorem cart_mp : MeasurePreserving cart :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv _)
private def warp (v : ℝ×ℝ) : ℝ×ℝ := (v.1/v.2,(v.1^2+v.2^2-1)/(2*v.2))
private def T (v : ℝ×ℝ) := (v.1^2+v.2^2+1)/(2*v.2)
private def tau (v : ℝ×ℝ) := sqrt (1+v.1^2+v.2^2)
def fromUpper (z : ℍ) : H := cart.symm (warp (upperCoords z))
private theorem tpos {v : ℝ×ℝ} (h : 0<v.2) : 0<T v := by unfold T; positivity
private theorem tau_warp (v : ℝ×ℝ) (h : 0<v.2) : tau (warp v) = T v := by
  dsimp [tau,warp]
  rw [sqrt_eq_iff_eq_sq (by positivity) (tpos h).le]
  unfold T
  field_simp; ring
private theorem cart_time (x : H) : timeCoord x = tau (cart x) := by
  unfold tau timeCoord
  congr 1
  change 1+‖x‖^2 = 1+(x 0)^2+(x 1)^2
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  simp; ring
private theorem image_warp : warp '' U = univ := by
  apply eq_univ_of_forall
  intro v
  have hs : |v.2| < tau v := by
    unfold tau; rw [lt_sqrt (abs_nonneg _),sq_abs]; nlinarith [sq_nonneg v.1]
  have d := sub_pos.mpr ((le_abs_self _).trans_lt hs)
  have e : (tau v)^2 = 1+v.1^2+v.2^2 := sq_sqrt (by positivity)
  let y := (tau v-v.2)⁻¹
  refine ⟨(v.1*y,y),inv_pos.mpr d,?_⟩
  apply Prod.ext
  · change v.1*y/y = v.1
    exact mul_div_cancel_right₀ _ (inv_ne_zero d.ne')
  · change ((v.1*y)^2+y^2-1)/(2*y)=v.2
    dsimp only [y]
    field_simp [d.ne']; nlinarith [e]
private theorem inj_warp : InjOn warp U := by
  intro u hu v hv e
  have h := congrArg tau e
  rw [tau_warp u hu,tau_warp v hv] at h
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  change u.1/u.2=v.1/v.2 at e₁
  change (u.1^2+u.2^2-1)/(2*u.2)=(v.1^2+v.2^2-1)/(2*v.2) at e₂
  have id (w : ℝ×ℝ) (hw : w∈U) : T w - (w.1^2+w.2^2-1)/(2*w.2) = w.2⁻¹ := by
    unfold T; field_simp [(show 0<w.2 from hw).ne']; ring
  have y := (id u hu).symm.trans (by rw [h,e₂,id v hv])
  have eqy : u.2=v.2 := inv_injective y
  apply Prod.ext _ eqy
  rw [eqy] at e₁
  exact (div_left_inj' (show 0<v.2 from hv).ne').mp e₁

private def jac (p : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] (ℝ×ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)
    !![1/p.2, -p.1/p.2^2; p.1/p.2,(p.2^2-p.1^2+1)/(2*p.2^2)])
private theorem warp_deriv (p : ℝ×ℝ) (hp : 0<p.2) : HasFDerivAt warp (jac p) p := by
  have dx := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  have dy := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  have one := hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) p
  have half := hasFDerivAt_const (𝕜:=ℝ) (2:ℝ)⁻¹ p
  have di := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p dy
  have d := (dx.mul di).prodMk (((((dx.mul dx).add (dy.mul dy)).sub one).mul half).mul di)
  convert d using 1
  · funext v
    apply Prod.ext <;> simp [warp,div_eq_mul_inv,pow_two]
    ring
  · unfold jac
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    ext <;> simp [ContinuousLinearMap.prod_apply,smul_eq_mul] <;> field_simp [hp.ne'] <;> ring
private theorem det_jac (p : ℝ×ℝ) (hp : 0<p.2) : (jac p).det = T p/p.2^2 := by
  simp only [jac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of,T]
  field_simp [hp.ne']; ring

private theorem measurable_fromUpper : Measurable fromUpper := by
  apply cart.symm.measurable.comp
  exact ((measurable_fst.div measurable_snd).prodMk
    (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2) |>.sub measurable_const).div
      (measurable_const.mul measurable_snd))).comp emb.measurable

theorem fromUpper_preserving : MeasurePreserving fromUpper upperArea area := by
  refine ⟨measurable_fromUpper,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fromUpper hs,upperArea,emb.comap_apply,withDensity_apply _ (emb.measurableSet_image.mpr (measurable_fromUpper hs)),
    area,withDensity_apply _ hs]
  let S := upperCoords '' (fromUpper ⁻¹' s)
  have mS : MeasurableSet S := emb.measurableSet_image.mpr (measurable_fromUpper hs)
  have sub : S ⊆ U := image_subset_iff.mpr fun z _ => z.im_pos
  have e : warp '' S = cart '' s := by
    ext v
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨fromUpper z,hz,cart.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      have v : cart x ∈ warp '' U := by rw [image_warp]; trivial
      obtain ⟨w,hw,eq⟩ := v
      obtain ⟨z,rfl⟩ := range_coords.symm ▸ hw
      exact ⟨upperCoords z,⟨z,by change cart.symm _ ∈ s; rw [eq,cart.symm_apply_apply]; exact hx,rfl⟩,eq⟩
  have ch := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mS
    (fun w hw => (warp_deriv w (sub hw)).hasFDerivWithinAt) (inj_warp.mono sub)
    (fun w => ENNReal.ofReal (tau w)⁻¹)
  rw [e,← cart_mp.setLIntegral_comp_emb cart.measurableEmbedding] at ch
  change (∫⁻ x in S, ENNReal.ofReal (x.2^2)⁻¹) = _
  rw [show density = (fun x : H => ENNReal.ofReal (tau (cart x))⁻¹) from funext (fun x => by simp [density,cart_time]),ch]
  apply setLIntegral_congr_fun mS
  apply ae_of_all
  intro w hw
  have hp : 0<w.2 := sub hw
  simp only [det_jac w hp,tau_warp w hp,abs_of_pos (div_pos (tpos hp) (sq_pos_of_pos hp)),
    ←ENNReal.ofReal_mul (div_nonneg (tpos hp).le (sq_nonneg _))]
  congr 1
  field_simp [(tpos hp).ne',hp.ne']

theorem upper_lorentz (p q : ℍ) : pairing (timeCoord (fromUpper p)) (fromUpper p) (fromUpper q) = Real.cosh (dist p q) := by
  have ht (z : ℍ) : timeCoord (fromUpper z) = T (upperCoords z) := by
    rw [cart_time,fromUpper,cart.apply_symm_apply,tau_warp _ z.im_pos]
  rw [pairing,ht,ht,PiLp.inner_apply,Fin.sum_univ_two,UpperHalfPlane.cosh_dist,Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
  change T (p.re,p.im)*T (q.re,q.im) -
    ((q.re/q.im)*(p.re/p.im)+((q.re^2+q.im^2-1)/(2*q.im))*((p.re^2+p.im^2-1)/(2*p.im))) =
      1+((p.re-q.re)*(p.re-q.re)+(p.im-q.im)*(p.im-q.im))/(2*p.im*q.im)
  unfold T
  field_simp [p.im_ne_zero,q.im_ne_zero]; ring

#print axioms fromUpper_preserving
#print axioms upper_lorentz
end CurvedKP.Planes.Hyperbolic
