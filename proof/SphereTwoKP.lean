import SeparablePolynomial
import ThresholdBernstein

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace CurvedKP.Planes

private def affine : Polynomial ℝ := (1+Polynomial.X)*Polynomial.C (1/2)
private def factor (n : ℕ) (c : ℝ) : Polynomial ℝ :=
  if 1<c then 0 else (binTail n ((1+c)/2)).comp affine
private theorem affine_eval (x : ℝ) : affine.eval x = (1+x)/2 := by simp [affine]; ring
private theorem aff_mem {x : ℝ} (hx : |x|≤1) : (1+x)/2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,h⟩ := abs_le.mp hx
  constructor <;> linarith

private theorem factor_range (n : ℕ) (c x : ℝ) (hx : |x|≤1) :
    (factor n c).eval x ∈ Icc (0:ℝ) 1 := by
  unfold factor
  split_ifs with h
  · simp
  · rw [Polynomial.eval_comp,affine_eval]
    exact binTail_range n (by linarith) (aff_mem hx)
private theorem factor_inc (n : ℕ) (c x : ℝ) (hx : |x|≤1) : 0 ≤ (factor n c).derivative.eval x := by
  unfold factor
  split_ifs with h
  · simp
  · simp only [Polynomial.derivative_comp,Polynomial.eval_mul,Polynomial.eval_comp,affine_eval]
    have d : affine.derivative.eval x = 1/2 := by simp [affine,Polynomial.derivative_mul]
    rw [d]
    exact mul_nonneg (by norm_num) (binTail_derivative_nonneg _ _ _ (aff_mem hx))

private theorem factor_limit (c x : ℝ) (hx : |x|≤1) (hne : x≠c) :
    Tendsto (fun n => (factor n c).eval x) atTop (𝓝 (if c≤x then 1 else 0)) := by
  by_cases h : 1<c
  · simp [factor,h,not_le.mpr ((abs_le.mp hx).2.trans_lt h),tendsto_const_nhds]
  · have lim := binTail_limit (a:=(1+c)/2) (x:=(1+x)/2) (by linarith) (aff_mem hx) (by intro e; apply hne; linarith)
    simpa only [factor,if_neg h,Polynomial.eval_comp,affine_eval,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),
      add_le_add_iff_left] using lim

variable {ι : Type*} [Fintype ι]
def closedCuts (P : ι → Sky) (a : ι → ℝ) := {x | ∀ i, a i ≤ reading P x i}
private def openCuts (P : ι → Sky) (a : ι → ℝ) := {x | ∀ i, a i < reading P x i}

private theorem hard_limit (P : ι → Sky) (a : ι → ℝ) :
    Tendsto (fun n => ∫ x, ∏ i, (factor n (a i)).eval (reading P x i) ∂area) atTop
      (𝓝 (area.real (closedCuts P a))) := by
  classical
  have b (i : ι) (x : Sky) : |reading P x i| ≤ 1 := by simpa only [reading,height] using
    (show |(inner (P i:Space) (x:Space):ℝ)| ≤ 1 by simpa using abs_real_inner_le_norm (P i:Space) (x:Space))
  have cont (i : ι) : Continuous (fun x => reading P x i) := (continuous_apply i).comp (reading_cont P)
  have mk : MeasurableSet (closedCuts P a) := by
    unfold closedCuts; rw [setOf_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (cont i).measurable)
  rw [←integral_indicator_one (μ:=area) mk]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    apply Continuous.aestronglyMeasurable
    exact continuous_finset_prod _ (fun i _ => (factor n (a i)).continuous.comp (cont i))
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro x
    have h i := factor_range n (a i) _ (b i x)
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (h i).1))]
    exact Finset.prod_le_one (fun i _ => (h i).1) (fun i _ => (h i).2)
  · have off : ∀ᵐ x ∂area, ∀ i, reading P x i ≠ a i := ae_all_iff.mpr fun i => by
      rw [ae_iff]; simpa only [not_not,reading] using height_atom (P i) (a i)
    filter_upwards [off] with x h
    have lim := tendsto_finset_prod Finset.univ (fun i _ => factor_limit (a i) _ (b i x) (h i))
    by_cases hx : ∀ i, a i ≤ reading P x i
    · simpa [indicator_of_mem (show x∈closedCuts P a from hx),hx] using lim
    · obtain ⟨j,hj⟩ := not_forall.mp hx
      have e : (∏ i, (if a i ≤ reading P x i then (1:ℝ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      simpa only [indicator_of_not_mem (show x∉closedCuts P a from hx),e] using lim

theorem spherical_closed_intersection (P Q : ι → Sky) (ord : ∀ i j, 0 ≤ gramDiff P Q i j) (a : ι → ℝ) :
    area.real (closedCuts Q a) ≤ area.real (closedCuts P a) := by
  classical
  apply le_of_tendsto_of_tendsto' (hard_limit Q a) (hard_limit P a)
  intro n
  have h := sphere_product_comparison P Q (fun i => factor n (a i)) ord
    (fun i x hx => (factor_range n (a i) x hx).1) (fun i => factor_inc n (a i))
  simp only [uniform,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤(4*π)⁻¹),smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by positivity : 0<(4*π)⁻¹)

private theorem spherical_open (P Q : ι → Sky) (ord : ∀ i j, 0 ≤ gramDiff P Q i j) (a : ι → ℝ) :
    area.real (openCuts Q a) ≤ area.real (openCuts P a) := by
  let w := fun t : ℕ => 1/((t:ℝ)+1)
  have hw (t : ℕ) : 0<w t := by unfold w; positivity
  have lim : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let C := fun (X : ι → Sky) (t : ℕ) => closedCuts X (fun i => a i+w t)
  have mono (X : ι → Sky) : Monotone (C X) := by
    intro s t hst x hx i
    have dec : w t ≤ w s := by apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hst 1
    exact (add_le_add_left dec _).trans (hx i)
  have eq (X : ι → Sky) : openCuts X a = ⋃ t, C X t := by
    ext x
    constructor
    · intro hx
      have ev : ∀ᶠ t in atTop, ∀ i, w t < reading X x i-a i :=
        eventually_all.mpr (fun i => lim.eventually_lt_const (sub_pos.mpr (hx i)))
      obtain ⟨t,ht⟩ := ev.exists
      refine mem_iUnion.mpr ⟨t,fun i => ?_⟩
      change a i + w t ≤ reading X x i
      linarith only [ht i]
    · intro hx i
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx
      have bound : a i+w t ≤ reading X x i := ht i
      change a i < reading X x i
      linarith only [bound,hw t]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  rw [eq,eq,(mono Q).measure_iUnion,(mono P).measure_iUnion]
  apply iSup_mono
  intro t
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (spherical_closed_intersection P Q ord (fun i => a i+w t))

def sphereDistance (p q : Sky) := arccos (height p q)
def sphereBall (p : Sky) (r : ℝ) := {x : Sky | sphereDistance p x ≤ r}

private def antipodes (P : ι → Sky) : ι → Sky := fun i => ⟨-(P i:Space),by simp [Metric.mem_sphere]⟩
private theorem open_measurable (P : ι → Sky) (a : ι → ℝ) : MeasurableSet (openCuts P a) := by
  unfold openCuts; rw [setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const ((continuous_apply i).comp (reading_cont P)).measurable)

private theorem cos_distance (p q : Sky) : cos (sphereDistance p q) = height p q := by
  have h : |height p q| ≤ 1 := by simpa only [height] using (show |(inner (p:Space) (q:Space):ℝ)|≤1 by simpa using abs_real_inner_le_norm (p:Space) (q:Space))
  exact cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

private theorem ball_iff (p x : Sky) (r : ℝ) (hr : 0≤r) :
    x ∈ sphereBall p r ↔ cos (min r π) ≤ height p x := by
  have hd : sphereDistance p x ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have mid : min r π ∈ Icc (0:ℝ) π := ⟨le_min hr pi_pos.le,min_le_right _ _⟩
  change sphereDistance p x ≤ r ↔ _
  rw [←cos_distance p x,strictAntiOn_cos.le_iff_le mid hd]
  exact ⟨fun h => le_min h hd.2,fun h => h.trans (min_le_left _ _)⟩

/-- Kneser–Poulsen for every finite family of closed geodesic disks on the ordinary
unit two-sphere with its canonical surface area. -/
theorem sphere_two_kneser_poulsen (P Q : ι → Sky) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (expands : ∀ i j, sphereDistance (P i) (P j) ≤ sphereDistance (Q i) (Q j)) :
    (volume : Measure Space).toSphere.real (⋃ i, sphereBall (P i) (r i)) ≤
      (volume : Measure Space).toSphere.real (⋃ i, sphereBall (Q i) (r i)) ∧
    (volume : Measure Space).toSphere.real (⋂ i, sphereBall (Q i) (r i)) ≤
      (volume : Measure Space).toSphere.real (⋂ i, sphereBall (P i) (r i)) := by
  classical
  let a := fun i => cos (min (r i) π)
  have ord (i j : ι) : 0 ≤ gramDiff P Q i j := by
    unfold gramDiff
    rw [←cos_distance,←cos_distance]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _) (expands i j))
  have inter (X : ι → Sky) : (⋂ i,sphereBall (X i) (r i))=closedCuts X a := by
    ext x; simp only [mem_iInter,closedCuts,reading,mem_setOf_eq,ball_iff _ _ _ (hr _),a]
  have uc (X : ι → Sky) : (⋃ i,sphereBall (X i) (r i))=(openCuts (antipodes X) (fun i => -a i))ᶜ := by
    ext x
    simp only [mem_iUnion,ball_iff _ _ _ (hr _),mem_compl_iff,openCuts,mem_setOf_eq,
      antipodes,reading,height,inner_neg_left,neg_lt_neg_iff,not_forall,not_lt,a]
  constructor
  · change area.real _ ≤ area.real _
    rw [uc,uc,measureReal_compl (open_measurable _ _),measureReal_compl (open_measurable _ _)]
    apply sub_le_sub_left
    apply spherical_open
    intro i j
    simpa only [gramDiff,height,antipodes,inner_neg_left,inner_neg_right,neg_neg] using ord i j
  · rw [inter,inter]
    exact spherical_closed_intersection P Q ord a

#print axioms spherical_closed_intersection
#print axioms sphere_two_kneser_poulsen
end CurvedKP.Planes
