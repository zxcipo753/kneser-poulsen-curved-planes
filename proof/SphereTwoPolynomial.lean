import SphereTwoExponential
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Real MeasureTheory Metric Set Filter MvPolynomial
open scoped ENNReal Topology BigOperators
namespace CurvedKP.Planes
attribute [local fun_prop] MvPolynomial.continuous_eval
set_option maxHeartbeats 1200000

private theorem compact_integral_deriv {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (f df : ℝ → K → ℝ) (cf : Continuous (Function.uncurry f))
    (cd : Continuous (Function.uncurry df)) (h : ∀ t x, HasDerivAt (fun r => f r x) (df t x) t) :
    HasDerivAt (fun r => ∫ x, f r x ∂μ) (∫ x, df 0 x ∂μ) 0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set K))).exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1 ×ˢ (univ : Set K)) cd.continuousOn
  have c (r : ℝ) : Continuous (f r) := cf.comp (continuous_const.prodMk continuous_id)
  have d (r : ℝ) : Continuous (df r) := cd.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (bound:=fun _ => B) zero_lt_one
    (.of_forall fun r => (c r).aestronglyMeasurable)
    ((c 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((d 0).aestronglyMeasurable) _ (integrable_const _) (.of_forall fun x r _ => h r x)).2
  apply ae_of_all
  intro x r hr
  exact hB (r,x) ⟨(abs_lt.mp (by simpa [Real.dist_eq] using hr)).imp le_of_lt le_of_lt, mem_univ _⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Poly (ι : Type*) := MvPolynomial ι ℝ

private def delta (k i : ι) : ℝ := if i=k then 1 else 0
private def shift (a : ι → ℝ) (k : ι) (s : ℝ) (i : ι) := a i+s*delta k i
private def test (p : Poly ι) (a z : ι → ℝ) := eval z p * exp (frequency a z)
private def mixedTest (p : Poly ι) (a z : ι → ℝ) (i j : ι) :=
  (eval z (pderiv i (pderiv j p)) + a j * eval z (pderiv i p) +
    a i * eval z (pderiv j p) + a i*a j*eval z p) * exp (frequency a z)
private def integrand (P Q : ι → Sky) (p : Poly ι) (a : ι → ℝ) (s : Mixed) :=
  weight s * ∑ i, ∑ j, gramDiff P Q i j * mixedTest p a (blend P Q s) i j

private theorem freq_shift (a z : ι → ℝ) (k : ι) (s : ℝ) :
    frequency (shift a k s) z = frequency a z+s*z k := by
  classical
  simp [frequency,shift,delta,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite]

private theorem exp_shift (a z : ι → ℝ) (k : ι) (r : ℝ) :
    HasDerivAt (fun s => exp (frequency (shift a k s) z)) (exp (frequency (shift a k r) z)*z k) r := by
  simp_rw [freq_shift]
  simpa using (((hasDerivAt_id r).mul_const (z k)).const_add (frequency a z)).exp

private theorem test_deriv (p : Poly ι) (a z : ι → ℝ) (k : ι) (r : ℝ) :
    HasDerivAt (fun s => test p (shift a k s) z) (test (p * X k) (shift a k r) z) r := by
  convert (exp_shift a z k r).const_mul (eval z p) using 1
  simp only [test,map_mul,eval_X]
  ring

private theorem mixed_deriv (p : Poly ι) (a z : ι → ℝ) (k i j : ι) (r : ℝ) :
    HasDerivAt (fun s => mixedTest p (shift a k s) z i j)
      (mixedTest (p*X k) (shift a k r) z i j) r := by
  have ds (l : ι) : HasDerivAt (fun s => shift a k s l) (delta k l) r := by
    simpa [shift] using (((hasDerivAt_id r).mul_const (delta k l)).const_add (a l))
  have m := (((((ds j).mul_const (eval z (pderiv i p))).const_add (eval z (pderiv i (pderiv j p)))).add
      ((ds i).mul_const (eval z (pderiv j p)))).add (((ds i).mul (ds j)).mul_const (eval z p))).mul (exp_shift a z k r)
  convert m using 1
  simp only [mixedTest,pderiv_mul,map_add,map_mul,eval_X]
  by_cases hi : i=k <;> by_cases hj : j=k
  all_goals
    have e₁ : (k=i) ↔ (i=k) := eq_comm
    have e₂ : (k=j) ↔ (j=k) := eq_comm
    simp only [pderiv_X,Pi.single_apply,delta,e₁,e₂,hi,hj,if_true,if_false,pderiv_one,
      map_zero,map_one,eq_self,ite_true,ite_false]
    ring

private theorem total_deriv (P Q : ι → Sky) (p : Poly ι) (a : ι → ℝ) (k : ι) (s : Mixed) (r : ℝ) :
    HasDerivAt (fun t => integrand P Q p (shift a k t) s)
      (integrand P Q (p*X k) (shift a k r) s) r := by
  exact (HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ =>
    (mixed_deriv p a (blend P Q s) k i j r).const_mul _))).const_mul _

omit [DecidableEq ι] in
private theorem continuous_test (p : Poly ι) : Continuous (fun v : (ι → ℝ) × (ι → ℝ) => test p v.1 v.2) := by
  unfold test frequency
  fun_prop (disch := exact p.continuous_eval)

omit [DecidableEq ι] in
private theorem continuous_integrand (P Q : ι → Sky) (p : Poly ι) :
    Continuous (fun v : (ι → ℝ) × Mixed => integrand P Q p v.1 v.2) := by
  unfold integrand mixedTest frequency
  fun_prop (disch := exact MvPolynomial.continuous_eval _)

private def identityFor (P Q : ι → Sky) (p : Poly ι) := ∀ a : ι → ℝ,
    (∫ x, test p a (reading P x) ∂uniform) - (∫ x, test p a (reading Q x) ∂uniform) =
      ∫ s, integrand P Q p a s ∂mixedMeasure

private theorem mulX_identity (P Q : ι → Sky) (p : Poly ι) (k : ι) (h : identityFor P Q p) :
    identityFor P Q (p*X k) := by
  intro a
  have cs : Continuous (shift a k) := continuous_pi (fun i => continuous_const.add (continuous_id.mul continuous_const))
  have ce (R : ι → Sky) (b : Poly ι) :
      Continuous (Function.uncurry (fun t x => test b (shift a k t) (reading R x))) := by
    change Continuous ((fun v : (ι → ℝ) × (ι → ℝ) => test b v.1 v.2) ∘
      (fun v : ℝ × Sky => (shift a k v.1, reading R v.2)))
    exact (continuous_test b).comp ((cs.comp continuous_fst).prodMk ((reading_cont R).comp continuous_snd))
  have de (R : ι → Sky) := compact_integral_deriv uniform (fun t x => test p (shift a k t) (reading R x)) (fun t x => test (p*X k) (shift a k t) (reading R x)) (ce R p) (ce R (p*X k))
    (fun r x => test_deriv p a (reading R x) k r)
  have cm (b : Poly ι) : Continuous (Function.uncurry (fun t s => integrand P Q b (shift a k t) s)) := by
    change Continuous ((fun v : (ι → ℝ) × Mixed => integrand P Q b v.1 v.2) ∘
      (fun v : ℝ × Mixed => (shift a k v.1, v.2)))
    exact (continuous_integrand P Q b).comp ((cs.comp continuous_fst).prodMk continuous_snd)
  have dm := compact_integral_deriv mixedMeasure (fun t s => integrand P Q p (shift a k t) s) (fun t s => integrand P Q (p*X k) (shift a k t) s) (cm p) (cm (p*X k))
    (fun r s => total_deriv P Q p a k s r)
  have eq : (fun t => (∫ x, test p (shift a k t) (reading P x) ∂uniform) -
      ∫ x, test p (shift a k t) (reading Q x) ∂uniform) =
      fun t => ∫ s, integrand P Q p (shift a k t) s ∂mixedMeasure := funext (fun t => h (shift a k t))
  have d := (de P).sub (de Q)
  rw [eq] at d
  have e : shift a k 0 = a := funext (fun i => by simp [shift])
  simpa only [e] using d.unique dm

private theorem polynomial_tilt (P Q : ι → Sky) (p : Poly ι) : identityFor P Q p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    intro a
    have e (s : Mixed) : integrand P Q (C b) a s =
        b*(weight s*gramForm a P Q*exp (frequency a (blend P Q s))) := by
      simp only [integrand,mixedTest,pderiv_C,map_zero,eval_zero,eval_C,mul_zero,zero_add,gramForm,
        Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [e]
    simp only [test,eval_C,integral_const_mul,←mul_sub]
    rw [exponential_identity]
  | add p q hp hq =>
    intro a
    have e (z : ι → ℝ) : test (p+q) a z = test p a z+test q a z := by simp [test,add_mul]
    have m (s : Mixed) : integrand P Q (p+q) a s = integrand P Q p a s+integrand P Q q a s := by
      have term (i j : ι) : mixedTest (p+q) a (blend P Q s) i j =
          mixedTest p a (blend P Q s) i j + mixedTest q a (blend P Q s) i j := by
        simp only [mixedTest,map_add]
        ring
      simp only [integrand,term,mul_add,Finset.sum_add_distrib]
    have ci (R : ι → Sky) (p : Poly ι) : Integrable (fun x => test p a (reading R x)) uniform :=
      ((continuous_test p).comp (continuous_const.prodMk (reading_cont R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have cm (p : Poly ι) : Integrable (integrand P Q p a) mixedMeasure :=
      ((continuous_integrand P Q p).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [e,m]
    rw [integral_add (ci P p) (ci P q),integral_add (ci Q p) (ci Q q),integral_add (cm p) (cm q)]
    linarith [hp a,hq a]
  | mul_X p k h => exact mulX_identity P Q p k h

/-- Spherical polynomial identity for arbitrary finite labeled configurations. -/
theorem spherical_polynomial_identity (P Q : ι → Sky) (p : Poly ι) :
    (∫ x, eval (reading P x) p ∂uniform) - (∫ x, eval (reading Q x) p ∂uniform) =
      ∫ s, weight s * ∑ i, ∑ j, gramDiff P Q i j * eval (blend P Q s) (pderiv i (pderiv j p))
        ∂mixedMeasure := by
  simpa [test,integrand,mixedTest,frequency] using polynomial_tilt P Q p 0

/-- A nonnegative off-diagonal polynomial Hessian on the cube compares the two areas. -/
theorem spherical_smooth_comparison (P Q : ι → Sky) (p : Poly ι)
    (ord : ∀ i j, 0 ≤ gramDiff P Q i j)
    (supermodular : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) → ∀ i j, i ≠ j → 0 ≤ eval z (pderiv i (pderiv j p))) :
    (∫ x, eval (reading Q x) p ∂uniform) ≤ ∫ x, eval (reading P x) p ∂uniform := by
  apply sub_nonneg.mp
  rw [spherical_polynomial_identity]
  apply integral_nonneg
  intro s
  apply mul_nonneg (mul_nonneg s.1.2.1 (sub_nonneg.mpr s.1.2.2))
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases h : i=j
  · subst j
    unfold gramDiff height
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    simp
  apply mul_nonneg (ord i j)
  apply supermodular _ _ i j h
  intro k
  have bound (R : ι → Sky) (x : Sky) : |reading R x k| ≤ 1 := by
    simpa [reading,height] using abs_real_inner_le_norm (R k:Space) (x:Space)
  unfold blend
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (s.1:ℝ)*1 + (1-(s.1:ℝ))*1 := by
      rw [abs_mul,abs_mul,abs_of_nonneg s.1.2.1,abs_of_nonneg (sub_nonneg.mpr s.1.2.2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (bound _ _) s.1.2.1)
        (mul_le_mul_of_nonneg_left (bound _ _) (sub_nonneg.mpr s.1.2.2))
    _ = 1 := by ring

#print axioms spherical_polynomial_identity
#print axioms spherical_smooth_comparison
end CurvedKP.Planes
