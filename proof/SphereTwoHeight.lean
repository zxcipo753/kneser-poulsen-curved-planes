import SphereTwoArea

noncomputable section
open Real MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace CurvedKP.Planes

instance : IsFiniteMeasure area := inferInstanceAs (IsFiniteMeasure (volume : Measure Space).toSphere)
def height (p x : Sky) : ℝ := inner (p:Space) (x:Space)

private theorem height_cont (p : Sky) : Continuous (height p) := continuous_const.inner continuous_subtype_val
private theorem height_bounds (p x : Sky) : |height p x| ≤ 1 := by
  simpa [height] using abs_real_inner_le_norm (p:Space) (x:Space)
private def opposite (p : Sky) : Sky := ⟨-(p:Space),by simp [mem_sphere_zero_iff_norm]⟩
private theorem height_neg (p x : Sky) : height (opposite p) x = -height p x := by simp [height,opposite]

theorem area_total : area.real univ = 4*π := by
  simp [area, measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_ofReal,
    (by positivity : 0 ≤ π * 4 / 3)]
  ring

private theorem strict_area (p : Sky) {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    area.real {x | c < height p x} = 2*π*(1-c) := by
  change (area {v : Sky | c < inner (p:Space) (v:Space)}).toReal = _
  rw [area_pos_cap p hc hc1,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hc1))]

private theorem hemisphere_lower (p : Sky) : 2*π ≤ area.real {x | 0 < height p x} := by
  have lim : Tendsto (fun s : ℝ => 2*π*(1-s)) (𝓝[>] 0) (𝓝 (2*π)) := by
    simpa using ((continuous_const.mul (continuous_const.sub continuous_id) :
      Continuous (fun s : ℝ => 2*π*(1-s))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with s hs h1
  rw [←strict_area p hs (le_of_lt h1)]
  exact measureReal_mono (fun x hx => show 0 < height p x from lt_trans (show 0<s from hs) hx)

private theorem pos_closed (p : Sky) {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    area.real {x | c ≤ height p x} = 2*π*(1-c) := by
  apply le_antisymm
  · have lim : Tendsto (fun s : ℝ => 2*π*(1-s)) (𝓝[<] c) (𝓝 (2*π*(1-c))) :=
      (continuous_const.mul (continuous_const.sub continuous_id) : Continuous (fun s : ℝ => 2*π*(1-s))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hc)] with s hs hp
    rw [← strict_area p hp ((le_of_lt hs).trans hc1)]
    exact measureReal_mono (fun x hx => show s < height p x from lt_of_lt_of_le (show s<c from hs) hx)
  · rw [←strict_area p hc hc1]
    exact measureReal_mono (fun x hx => show _ ≤ height p x from le_of_lt hx)

private theorem complement_sum (p : Sky) (c : ℝ) :
    area.real {x | c ≤ height p x} + area.real {x | -c < height (opposite p) x} = 4*π := by
  have eq : {x | -c < height (opposite p) x} = {x | c ≤ height p x}ᶜ := by
    ext x
    simp [height_neg]
  rw [eq,measureReal_add_measureReal_compl (measurableSet_le measurable_const (height_cont p).measurable),area_total]

private theorem closed_area (p : Sky) {c : ℝ} (hc : -1≤c) (hc1 : c≤1) :
    area.real {x | c ≤ height p x} = 2*π*(1-c) := by
  rcases lt_trichotomy c 0 with h|rfl|h
  · have eq := complement_sum p c
    rw [strict_area _ (neg_pos.mpr h) (by linarith)] at eq
    linarith
  · have eq := complement_sum p 0
    simp only [neg_zero,sub_zero,mul_one] at *
    have hp := hemisphere_lower p
    have hq := hemisphere_lower (opposite p)
    have inc : area.real {x | 0 < height p x} ≤ area.real {x | 0 ≤ height p x} :=
      measureReal_mono (fun x hx => show _ ≤ height p x from le_of_lt hx)
    linarith
  · exact pos_closed p h hc1

/-- The Archimedean zone law as an equality of Borel measures. -/
theorem height_law (p : Sky) : area.map (height p) =
    ENNReal.ofReal (2*π) • volume.restrict (Icc (-1:ℝ) 1) := by
  apply Measure.ext_of_Ici
  intro c
  rw [Measure.map_apply (height_cont p).measurable measurableSet_Ici,Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ici]
  change area {x | c ≤ height p x} = ENNReal.ofReal (2*π) * volume (Ici c ∩ Icc (-1:ℝ) 1)
  have right (b : ℝ) : Ici c ∩ Icc b 1 = Icc (max c b) 1 := by
    ext z; simp [and_assoc,and_left_comm,and_comm]
  rw [right,Real.volume_Icc]
  have nn : 0 ≤ 2*π := by positivity
  rw [←ENNReal.ofReal_mul nn, ← ENNReal.ofReal_toReal (measure_ne_top area {x | c ≤ height p x})]
  rcases lt_or_ge c (-1) with h|h
  · have eq : {x | c ≤ height p x} = univ := eq_univ_of_forall (fun x =>
      (le_of_lt h).trans (abs_le.mp (height_bounds p x)).1)
    rw [eq,←measureReal_def,area_total,max_eq_right h.le]; congr 1; ring
  · rw [max_eq_left h]
    by_cases h1 : c≤1
    · rw [←measureReal_def,closed_area p h h1]
    · have eq : {x | c ≤ height p x} = ∅ :=
        eq_empty_iff_forall_not_mem.mpr (fun x hx => h1 (hx.trans (abs_le.mp (height_bounds p x)).2))
      simp [eq, mul_nonpos_of_nonneg_of_nonpos nn (sub_nonpos.mpr (le_of_not_ge h1))]

/-- Every boundary circle and each singleton polar level have area zero. -/
theorem height_atom (p : Sky) (t : ℝ) : area {x | height p x = t} = 0 := by
  change area (height p ⁻¹' {t}) = 0
  rw [← Measure.map_apply (height_cont p).measurable (measurableSet_singleton t),height_law]
  simp

/-- Spherical exponential transform against unnormalized intrinsic surface area.
The radial function includes its continuous value one at zero frequency. -/
theorem sphere_laplace (w : Space) :
    (∫ x : Sky, exp (inner w (x:Space)) ∂area) = 4*π*SphereTwo.radial ‖w‖ 1 := by
  by_cases hw : w=0
  · subst w
    simpa [SphereTwo.radial,measureReal_def] using area_total
  have hn := norm_pos_iff.mpr hw
  let p : Sky := ⟨‖w‖⁻¹ • w, by simp [mem_sphere_zero_iff_norm, norm_smul,abs_of_pos hn,hn.ne']⟩
  have ip (x : Sky) : inner w (x:Space) = ‖w‖ * height p x := by
    change _ = ‖w‖ * inner (‖w‖⁻¹ • w) (x:Space)
    rw [real_inner_smul_left,← mul_assoc, mul_inv_cancel₀ hn.ne',one_mul]
  simp_rw [ip]
  rw [← integral_map (height_cont p).measurable.aemeasurable
    (f := fun s : ℝ => exp (‖w‖*s)) (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
    height_law,integral_smul_measure,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  rw [intervalIntegral.integral_comp_mul_left _ hn.ne',integral_exp]
  simp [SphereTwo.radial,hn.ne',ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),Real.sinh_eq]
  ring

#print axioms height_atom
#print axioms sphere_laplace
#print axioms area_total
#print axioms height_law
end CurvedKP.Planes
