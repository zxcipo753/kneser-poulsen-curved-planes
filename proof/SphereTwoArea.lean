import PlaneCoordinates
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals
import SphereTwoKernel

noncomputable section
open Real MeasureTheory Metric Set Filter
open scoped ENNReal Pointwise Topology

namespace CurvedKP.Planes
abbrev Space := Coordinates.E 3
abbrev Sky := sphere (0 : Space) 1
def area : Measure Sky := (volume : Measure Space).toSphere

private def cap (p : Space) (c : ℝ) : Set Sky := {v | c < inner p (v : Space)}
private def cone (p : Space) (c : ℝ) := {x : Space | ‖x‖ < 1 ∧ c*‖x‖ < inner p x}

private theorem cone_eq (p : Space) (c : ℝ) :
    Ioo (0:ℝ) 1 • ((↑) '' cap p c : Set Space) = cone p c := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    have n : ‖(v:Space)‖ = 1 := by simp
    change c < inner p (v:Space) at hv
    change ‖r • (v:Space)‖ < 1 ∧ c * ‖r • (v:Space)‖ < inner p (r • (v:Space))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, n, mul_one, real_inner_smul_right]
    exact ⟨hr.2, by nlinarith [mul_pos hr.1 (sub_pos.mpr hv)]⟩
  · rintro ⟨hx,hc⟩
    have h : 0 < ‖x‖ := by
      by_contra! bad
      have : x = 0 := norm_eq_zero.mp (le_antisymm bad (norm_nonneg _))
      simp [this] at hc
    let v : Sky := ⟨‖x‖⁻¹ • x, by simp [mem_sphere_zero_iff_norm, norm_smul, abs_of_pos h, h.ne']⟩
    refine ⟨‖x‖,⟨h,hx⟩,v,⟨v,?_,rfl⟩,?_⟩
    · change c < inner p (‖x‖⁻¹ • x)
      rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ h]
      exact hc
    · change ‖x‖ • ‖x‖⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

private def sectionSq (c z : ℝ) := min (1-z^2) ((z/c)^2-z^2)

private theorem slice_ball {c z : ℝ} (hc : 0<c) (hz : 0<z) :
    {y : Coordinates.E 2 | z^2 + ‖y‖^2 < 1 ∧ c * sqrt (z^2+‖y‖^2) < z}
      = ball 0 (sqrt (sectionSq c z)) := by
  ext y
  rw [mem_ball_zero_iff]
  simp only [mem_setOf_eq, sectionSq, Real.lt_sqrt (norm_nonneg y), lt_min_iff]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ z^2+‖y‖^2)
  have hz' : 0 < z / c := div_pos hz hc
  have cmp : c * sqrt (z^2 + ‖y‖^2) < z ↔ z^2 + ‖y‖^2 < (z/c)^2 := by
    rw [mul_comm c, ← lt_div_iff₀ hc, ← hsq, Real.sqrt_sq (Real.sqrt_nonneg _),
      sq_lt_sq₀ (Real.sqrt_nonneg _) hz'.le]
  rw [cmp]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

private theorem cone_slices (p : Sky) (c : ℝ) (hc : 0<c) (hc1 : c ≤ 1) :
    volume (cone (p:Space) c) =
      ∫⁻ z in Ioo (0:ℝ) 1, ENNReal.ofReal (π * sectionSq c z) := by
  obtain ⟨R,hR⟩ := Coordinates.align_first (p:Space)
  let G := (Coordinates.split 2).symm

  let K := cone (p:Space) c
  have mK : MeasurableSet K := ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id))).measurableSet
  have gp := (R.symm.measurePreserving.comp (Coordinates.split_preserving 2).symm)
  rw [← gp.measure_preimage mK.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (gp.measurable mK), ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro z
  have sl (y : Coordinates.E 2) : (z,y) ∈ (R.symm ∘ G) ⁻¹' K ↔
      z^2 + ‖y‖^2 < 1 ∧ c * sqrt (z^2 + ‖y‖^2) < z := by
    have eq := (Coordinates.split 2).apply_symm_apply (z,y)
    have e₁ : (G (z,y)) 0 = z := congrArg Prod.fst eq
    have e₂ : Coordinates.tail (G (z,y)) = y := congrArg Prod.snd eq
    have norm := Coordinates.norm_sq_head_tail (G (z,y))
    rw [e₁,e₂] at norm
    have sqr : sqrt (z^2 + ‖y‖^2) = ‖G (z,y)‖ := by rw [←norm,Real.sqrt_sq (norm_nonneg _)]
    have ip : inner (p:Space) (R.symm (G (z,y))) = z := by
      rw [← R.inner_map_map, R.apply_symm_apply,hR, EuclideanSpace.inner_single_left, e₁]
      simp
    change (‖R.symm (G (z,y))‖ < 1 ∧ c * ‖R.symm (G (z,y))‖ < inner (p:Space) _) ↔ _
    simp only [Function.comp_apply, R.symm.norm_map,ip,sqr,←norm]
    norm_num [sq_lt_one_iff_abs_lt_one,abs_of_nonneg (norm_nonneg _)]
  change volume {y : Coordinates.E 2 | (z,y) ∈ (R.symm ∘ G) ⁻¹' K} = _
  simp_rw [sl]
  by_cases hz : z ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hz, slice_ball hc hz.1, EuclideanSpace.volume_ball_fin_two]
    have hz' : z ≤ z/c := (le_div_iff₀ hc).mpr (by nlinarith [hz.1])
    have hsq : 0 ≤ sectionSq c z := le_min (by nlinarith [hz.1,hz.2,mul_pos hz.1 (sub_pos.mpr hz.2)])
      (sub_nonneg.mpr ((sq_le_sq₀ hz.1.le (hz.1.le.trans hz')).mpr hz'))
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hsq, mul_comm π,
      ENNReal.ofReal_mul hsq]
  · rw [indicator_of_not_mem hz]
    suffices {y : Coordinates.E 2 | z ^ 2 + ‖y‖ ^ 2 < 1 ∧ c * sqrt (z ^ 2 + ‖y‖ ^ 2) < z} = ∅ by simp [this]
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro y ⟨h₁,h₂⟩
    exact hz ⟨lt_of_le_of_lt (by positivity) h₂, by nlinarith [sq_nonneg ‖y‖,sq_nonneg (z-1)]⟩

private theorem section_integral {c : ℝ} (hc : 0<c) (hc1 : c ≤ 1) :
    (∫ z in (0:ℝ)..1, sectionSq c z) = (2/3)*(1-c) := by
  have cont : Continuous (sectionSq c) :=
    (continuous_const.sub (continuous_id.pow 2)).min
      (((continuous_id.div_const c).pow 2).sub (continuous_id.pow 2))
  rw [← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 c)
    (cont.intervalIntegrable c 1)]
  have low : (∫ z in (0:ℝ)..c, sectionSq c z) = (c⁻¹^2-1) * (c^3/3) := by
    calc
      _ = ∫ z in (0:ℝ)..c, (c⁻¹^2-1)*z^2 := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hc.le] at hz
        have h := (div_le_one hc).mpr hz.2
        have k := div_nonneg hz.1 hc.le
        rw [sectionSq, min_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤1+z/c)])]
        rw [div_eq_mul_inv]; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have high : (∫ z in c..1, sectionSq c z) = (1-c)-(1-c^3)/3 := by
    calc
      _ = ∫ z in c..1, 1-z^2 := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hc1] at hz
        have h := (one_le_div hc).mpr hz.1
        exact min_eq_left (by nlinarith [sq_nonneg (z/c-1)])
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun z : ℝ => z^2)
          (continuous_const.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
          integral_pow,intervalIntegral.integral_const]
        norm_num
  rw [low,high]
  field_simp; ring

/-- Intrinsic surface area of an open cap north of a strictly positive latitude. -/
theorem area_pos_cap (p : Sky) {c : ℝ} (hc : 0<c) (hc1 : c ≤ 1) :
    area {v : Sky | c < inner (p:Space) (v:Space)} = ENNReal.ofReal (2*π*(1-c)) := by
  have meas : MeasurableSet (cap (p:Space) c) :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  change (volume : Measure Space).toSphere (cap (p:Space) c) = _
  rw [Measure.toSphere_apply' _ meas,cone_eq,cone_slices p c hc hc1]
  have cont : Continuous (fun z : ℝ => π * sectionSq c z) := by unfold sectionSq; fun_prop
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (cont.intervalIntegrable 0 1).1, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, section_integral hc hc1]
  · simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_ofNat (n:=3), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    congr 1; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz' : z ≤ z/c := (le_div_iff₀ hc).mpr (by nlinarith [hz.1,mul_nonneg hz.1.le (sub_nonneg.mpr hc1)])
    apply mul_nonneg pi_pos.le
    exact le_min (by nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (by linarith [hz.1] : 0≤1+z)])
      (sub_nonneg.mpr ((sq_le_sq₀ hz.1.le (hz.1.le.trans hz')).mpr hz'))

#print axioms area_pos_cap
end CurvedKP.Planes
