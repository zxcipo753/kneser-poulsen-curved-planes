import HyperbolicPolynomial
import HyperbolicBoundaries
import SeparablePolynomial
import ThresholdBernstein

noncomputable section
open Real MeasureTheory Set Filter MvPolynomial
open scoped ENNReal Topology
namespace CurvedKP.Planes.Hyperbolic
variable {ι : Type*} [Fintype ι]
private def joint (intersection : Bool) (z : ι → ℝ) : ℝ :=
  if intersection then ∏ i, z i else 1-∏ i, (1-z i)
private def disks (intersection : Bool) (P : ι → H) (a : ι → ℝ) : Set H :=
  if intersection then {x | ∀ i, a i ≤ sample P x i} else {x | ∃ i, a i ≤ sample P x i}

private theorem joint_bound [Nonempty ι] (b : Bool) (z : ι → ℝ) (hz : ∀ i, z i∈Icc 0 1) :
    |joint b z| ≤ ∑ i, z i := by
  classical
  cases b
  · simp only [joint,Bool.false_eq_true,if_false]
    have nn (i : ι) := sub_nonneg.mpr (hz i).2
    have up (i : ι) : 1-z i ≤ 1 := sub_le_self _ (hz i).1
    rw [abs_of_nonneg (sub_nonneg.mpr (Finset.prod_le_one (fun i _ => nn i) (fun i _ => up i)))]
    suffices ∀ s : Finset ι, 1-∏ i ∈ s, (1-z i) ≤ ∑ i ∈ s, z i from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have ub := Finset.prod_le_one (s:=s) (fun i _ => nn i) (fun i _ => up i)
      nlinarith [mul_nonneg (hz i).1 (sub_nonneg.mpr ub)]
  · simp only [joint,if_true,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hz i).1))]
    let k := Classical.arbitrary ι
    calc
      _ = z k * ∏ i ∈ Finset.univ.erase k, z i := (Finset.mul_prod_erase _ z (Finset.mem_univ k)).symm
      _ ≤ z k * 1 := mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun i _ => (hz i).1) (fun i _ => (hz i).2)) (hz k).1
      _ ≤ _ := by simpa using Finset.single_le_sum (s:=Finset.univ) (f:=z) (fun i _ => (hz i).1) (Finset.mem_univ k)

omit [Fintype ι] in
private theorem val_range (P : ι → H) (x : H) (i : ι) : sample P x i ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (one_le_lorentz _ _)))⟩

private theorem soft (P Q : ι → H) [Nonempty ι] (g : ι → Polynomial ℝ)
    (ord : ∀ i j, lorentz (P i) (P j) ≤ lorentz (Q i) (Q j))
    (g0 : ∀ i, (g i).eval 0 = 0) (gg : ∀ i z, z∈Icc (0:ℝ) 1 → (g i).eval z∈Icc 0 1)
    (dg : ∀ i z, z∈Icc (0:ℝ) 1 → 0 ≤ (g i).derivative.eval z) :
    ((∫ x, joint true (fun i => (g i).eval (sample Q x i)) ∂area) ≤
      ∫ x, joint true (fun i => (g i).eval (sample P x i)) ∂area) ∧
    ((∫ x, joint false (fun i => (g i).eval (sample P x i)) ∂area) ≤
      ∫ x, joint false (fun i => (g i).eval (sample Q x i)) ∂area) := by
  classical
  have zero (p : Poly ι) : coeff 0 p = eval 0 p := by rw [MvPolynomial.eval_zero]; rfl
  constructor
  · have z : coeff 0 (productPoly g) = 0 := by rw [zero,productPoly_eval]; simp [g0]
    have h := hyperbolic_smooth_comparison P Q (productPoly g) z ord (by
      intro v hv i j hij
      rw [productPoly_mixed _ _ _ _ hij]
      exact mul_nonneg (mul_nonneg (dg i _ (hv i)) (dg j _ (hv j))) (Finset.prod_nonneg (fun k _ => (gg k _ (hv k)).1)))
    simpa only [joint,if_true,productPoly_eval] using h
  · let f := fun i => 1-g i
    let p := productPoly f - 1
    have z : coeff 0 p=0 := by rw [zero]; simp only [p,map_sub,map_one,productPoly_eval,f,Polynomial.eval_sub,Polynomial.eval_one,Pi.zero_apply,g0,sub_zero,Finset.prod_const_one,sub_self]
    have h := hyperbolic_smooth_comparison P Q p z ord (by
      intro v hv i j hij
      simp only [p,map_sub,pderiv_one,sub_zero,productPoly_mixed _ _ _ _ hij,f,
        Polynomial.derivative_sub,Polynomial.derivative_one,zero_sub,Polynomial.eval_neg,neg_mul_neg,
        Polynomial.eval_sub,Polynomial.eval_one]
      exact mul_nonneg (mul_nonneg (dg i _ (hv i)) (dg j _ (hv j))) (Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (gg k _ (hv k)).2)))
    have e (v : ι → ℝ) : eval v p = -joint false (fun i => (g i).eval (v i)) := by
      simp [p,joint,productPoly_eval,f]
    simp_rw [e,integral_neg] at h
    exact neg_le_neg_iff.mp h

private def G (n : ℕ) (a : ℝ) := binTail (n+1) a
private def testValue (P : ι → H) (a : ι → ℝ) (b : Bool) (n : ℕ) (x : H) :=
  joint b (fun i => (G n (a i)).eval (sample P x i))
private theorem hard [Nonempty ι] (P : ι → H) (a : ι → ℝ) (ha : ∀ i, a i ∈ Ioc (0:ℝ) 1) (b : Bool) :
    Tendsto (fun n => ∫ x, testValue P a b n x ∂area) atTop (𝓝 (area.real (disks b P a))) ∧ area (disks b P a) < ⊤ := by
  classical
  let K := disks b P a
  have cont (i : ι) : Continuous (fun x => sample P x i) := by unfold sample lorentz pairing; fun_prop
  have mk : MeasurableSet K := by
    cases b
    · change MeasurableSet {x | ∃ i, a i ≤ sample P x i}
      rw [setOf_exists]; exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (cont i).measurable
    · change MeasurableSet {x | ∀ i, a i ≤ sample P x i}
      rw [setOf_forall]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (cont i).measurable
  let B := fun x => ∑ i, sample P x i/a i
  have ib : Integrable B area := integrable_finset_sum _ (fun i _ => (sample_integrable (P i)).div_const _)
  have mg (n : ℕ) : AEStronglyMeasurable (testValue P a b n) area := by
    have cg i := (G n (a i)).continuous.comp (cont i)
    cases b <;> unfold testValue joint <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact (continuous_const.sub (continuous_finset_prod _ (fun i _ => continuous_const.sub (cg i)))).aestronglyMeasurable
    · exact (continuous_finset_prod _ (fun i _ => cg i)).aestronglyMeasurable
  have bound (n : ℕ) (x : H) : ‖testValue P a b n x‖ ≤ B x := by
    apply (joint_bound _ _ (fun i => binTail_range _ (ha i).2 (val_range P x i))).trans
    exact Finset.sum_le_sum (fun i _ => binTail_markov (Nat.succ_pos n) (ha i).1 (ha i).2 (val_range P x i))
  have some (x : H) (hx : x∈K) : ∃ i, a i ≤ sample P x i := by
    cases b
    · exact hx
    · exact ⟨Classical.arbitrary ι,hx _⟩
  have hardBound (x : H) : ‖K.indicator (fun _ => (1:ℝ)) x‖ ≤ B x := by
    by_cases hx : x∈K
    · obtain ⟨i,hi⟩ := some x hx
      rw [indicator_of_mem hx,norm_one]
      exact ((one_le_div (ha i).1).mpr hi).trans (Finset.single_le_sum
        (fun k _ => div_nonneg (val_range P x k).1 (ha k).1.le) (Finset.mem_univ i))
    · rw [indicator_of_not_mem hx,norm_zero]
      exact Finset.sum_nonneg (fun k _ => div_nonneg (val_range P x k).1 (ha k).1.le)
  have hInt := ib.mono' (measurable_const.indicator mk).aestronglyMeasurable (ae_of_all _ hardBound)
  constructor
  · change Tendsto _ _ (𝓝 (area.real K))
    rw [←integral_indicator_one (μ:=area) mk]
    apply tendsto_integral_of_dominated_convergence B mg ib (fun n => ae_of_all _ (bound n))
    have off : ∀ᵐ x ∂area, ∀ i, sample P x i ≠ a i := ae_all_iff.mpr (fun i => by
      rw [ae_iff]
      apply measure_mono_null _ (lorentz_atom (P i) (-(log (a i))))
      intro x hx
      change lorentz (P i) x = _
      have e : exp (-lorentz (P i) x) = a i := not_ne_iff.mp hx
      rw [←e,log_exp,neg_neg])
    filter_upwards [off] with x hx
    let zz := fun i => if a i ≤ sample P x i then (1:ℝ) else 0
    have lim (i) : Tendsto (fun n => (G n (a i)).eval (sample P x i)) atTop (𝓝 (zz i)) :=
      (binTail_limit (ha i).2 (val_range P x i) (hx i)).comp (tendsto_add_atTop_nat 1)
    cases b
    · have l := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tendsto_finset_prod Finset.univ (fun i _ => (tendsto_const_nhds (x:=(1:ℝ))).sub (lim i)))
      by_cases h : ∃ i, a i ≤ sample P x i
      · obtain ⟨i,hi⟩ := h
        have pr : (∏ k, (1-zz k)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zz,hi])
        simpa only [testValue,joint,Bool.false_eq_true,if_false,pr,sub_zero,
          indicator_of_mem (show x∈K from ⟨i,hi⟩),Pi.one_apply] using l
      · have all (i) : ¬a i ≤ sample P x i := fun hi => h ⟨i,hi⟩
        simpa [testValue,joint,indicator_of_not_mem (show x∉K from h),zz,all] using l
    · have l := tendsto_finset_prod Finset.univ (fun i _ => lim i)
      by_cases h : ∀ i, a i ≤ sample P x i
      · simpa [testValue,joint,indicator_of_mem (show x∈K from h),zz,h] using l
      · obtain ⟨i,hi⟩ := not_forall.mp h
        have pr : (∏ k, zz k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        simpa only [testValue,joint,if_true,pr,indicator_of_not_mem (show x∉K from h)] using l
  · exact (integrableOn_const.mp ((integrable_indicator_iff mk).mp hInt)).resolve_left one_ne_zero

/-- Area comparison for positive coordinate thresholds, in extended nonnegative reals. -/
theorem hyperbolic_thresholds (P Q : ι → H) (a : ι → ℝ) (ha : ∀ i, a i ∈ Ioc (0:ℝ) 1)
    (ord : ∀ i j, lorentz (P i) (P j) ≤ lorentz (Q i) (Q j)) :
    area {x | ∃ i, a i ≤ sample P x i} ≤ area {x | ∃ i, a i ≤ sample Q x i} ∧
    area {x | ∀ i, a i ≤ sample Q x i} ≤ area {x | ∀ i, a i ≤ sample P x i} := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    have h n := soft P Q (fun i => G n (a i)) ord (fun i => binTail_at_zero (Nat.succ_pos n) (ha i).1 (ha i).2)
      (fun i _ hx => binTail_range _ (ha i).2 hx) (fun i => binTail_derivative_nonneg _ (a i))
    have compare (R S : ι → H) (b : Bool) (hs : ∀ n, (∫ x, testValue R a b n x ∂area) ≤ ∫ x, testValue S a b n x ∂area) :
        area (disks b R a) ≤ area (disks b S a) := by
      have r := hard R a ha b
      have s := hard S a ha b
      exact (ENNReal.toReal_le_toReal r.2.ne s.2.ne).mp (le_of_tendsto_of_tendsto' r.1 s.1 hs)
    exact ⟨compare P Q false (fun n => (h n).2),compare Q P true (fun n => (h n).1)⟩

#print axioms hyperbolic_thresholds
end CurvedKP.Planes.Hyperbolic
