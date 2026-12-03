import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic

noncomputable section
open Finset Filter Polynomial
open scoped Topology unitInterval
namespace CurvedKP.Planes

/-- The binomial upper tail, written as one minus its lower tail. -/
def cutoffPoly (n L : ℕ) : Polynomial ℝ := 1 - ∑ k ∈ range L, bernsteinPolynomial ℝ n k
def binTail (n : ℕ) (a : ℝ) := cutoffPoly n ⌈(n:ℝ)*a⌉₊

private theorem cutoff_upper (n L : ℕ) (h : L ≤ n+1) :
    cutoffPoly n L = ∑ k ∈ Ico L (n+1), bernsteinPolynomial ℝ n k := by
  unfold cutoffPoly
  rw [← bernsteinPolynomial.sum ℝ n,←sum_range_add_sum_Ico _ h]
  abel

private theorem cutoff_deriv (n k : ℕ) :
    (cutoffPoly n (k+1)).derivative = (n:Polynomial ℝ)*bernsteinPolynomial ℝ (n-1) k := by
  induction k with
  | zero => simp [cutoffPoly,bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    have e : cutoffPoly n (k+1+1) = cutoffPoly n (k+1) - bernsteinPolynomial ℝ n (k+1) := by
      unfold cutoffPoly; rw [sum_range_succ]; ring
    rw [e,Polynomial.derivative_sub,ih,bernsteinPolynomial.derivative_succ]
    ring

private theorem basis_nonneg (n k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x := bernstein_nonneg (x:=⟨x,hx⟩)

theorem binTail_derivative_nonneg (n : ℕ) (a x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (binTail n a).derivative.eval x := by
  unfold binTail
  cases h : ⌈(n:ℝ)*a⌉₊ with
  | zero => simp [cutoffPoly]
  | succ k =>
    rw [cutoff_deriv,eval_mul,eval_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (basis_nonneg _ _ _ hx)

private theorem cutoff_le (n : ℕ) {a : ℝ} (ha : a≤1) : ⌈(n:ℝ)*a⌉₊ ≤ n :=
  Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n))

theorem binTail_range (n : ℕ) {a x : ℝ} (ha : a≤1) (hx : x ∈ Set.Icc 0 1) :
    (binTail n a).eval x ∈ Set.Icc 0 1 := by
  constructor
  · rw [binTail,cutoff_upper _ _ ((cutoff_le n ha).trans (Nat.le_succ _)),Polynomial.eval_finset_sum]
    exact sum_nonneg fun i _ => basis_nonneg n i x hx
  · simp only [binTail,cutoffPoly,eval_sub,eval_one,Polynomial.eval_finset_sum,sub_le_self_iff]
    exact sum_nonneg fun i _ => basis_nonneg n i x hx

private theorem variance_sum (n : ℕ) (hn : 0 < (n:ℝ)) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    (∑ k ∈ range (n+1), (x-(k:ℝ)/n)^2 * (bernsteinPolynomial ℝ n k).eval x) = x*(1-x)/n := by
  rw [Finset.sum_range]
  exact bernstein.variance hn ⟨x,hx⟩

private theorem bad_mass {n : ℕ} (hn : 0 < (n:ℝ)) (x : ℝ) (hx : x ∈ Set.Icc 0 1)
    {δ : ℝ} (hd : 0<δ) (S : Finset ℕ) (hs : S ⊆ range (n+1))
    (away : ∀ k ∈ S, δ ≤ |x-(k:ℝ)/n|) :
    (∑ k ∈ S, (bernsteinPolynomial ℝ n k).eval x) ≤ (x*(1-x)/δ^2)/n := by
  have pos := sq_pos_of_pos hd
  rw [div_right_comm,le_div_iff₀ pos,Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ S, (x-(k:ℝ)/n)^2 * (bernsteinPolynomial ℝ n k).eval x := by
      apply sum_le_sum
      intro k hk
      rw [mul_comm _ (δ^2)]
      apply mul_le_mul_of_nonneg_right _ (basis_nonneg n k x hx)
      simpa only [sq_abs] using (sq_le_sq₀ hd.le (abs_nonneg _)).mpr (away k hk)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => mul_nonneg (sq_nonneg _) (basis_nonneg n k x hx))
    _ = _ := variance_sum n hn x hx

/-- Convergence at each continuity point of the threshold indicator. -/
theorem binTail_limit {a x : ℝ} (ha : a≤1) (hx : x ∈ Set.Icc 0 1) (hne : x ≠ a) :
    Tendsto (fun n : ℕ => (binTail n a).eval x) atTop (𝓝 (if a≤x then 1 else 0)) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_neg (not_le.mpr h)]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (x*(1-x)/(a-x)^2)) (.of_forall (fun n => (binTail_range n ha hx).1))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    rw [binTail,cutoff_upper _ _ ((cutoff_le n ha).trans (Nat.le_succ _)),Polynomial.eval_finset_sum]
    apply bad_mass hn' x hx (sub_pos.mpr h) _ (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
    intro k hk
    have hka := Nat.ceil_le.mp (mem_Ico.mp hk).1
    have q : a ≤ (k:ℝ)/n := (le_div_iff₀ hn').mpr (by linarith)
    exact le_trans (by linarith : a-x ≤ - (x-(k:ℝ)/n)) (neg_le_abs _)
  · rw [if_pos h.le]
    have low : Tendsto (fun n : ℕ => 1 - (binTail n a).eval x) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (x*(1-x)/(x-a)^2))
        (.of_forall (fun n => sub_nonneg.mpr (binTail_range n ha hx).2))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      simp only [binTail,cutoffPoly,eval_sub,eval_one,sub_sub_cancel,Polynomial.eval_finset_sum]
      apply bad_mass hn' x hx (sub_pos.mpr h) _ (range_mono ((cutoff_le n ha).trans (Nat.le_succ _)))
      intro k hk
      have hka := Nat.lt_ceil.mp (mem_range.mp hk)
      have q : (k:ℝ)/n < a := (div_lt_iff₀ hn').mpr (by linarith)
      exact le_trans (by linarith : x-a ≤ x-(k:ℝ)/n) (le_abs_self _)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub low

/-- Markov's bound supplies an integrable majorant on the infinite-area plane.
Positive degree and positive threshold also force the constant term to vanish. -/
theorem binTail_markov {n : ℕ} (hn : 0<n) {a x : ℝ} (ha : 0<a) (ha1 : a≤1) (hx : x∈Set.Icc 0 1) :
    (binTail n a).eval x ≤ x/a := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ ha, binTail,cutoff_upper _ _ ((cutoff_le n ha1).trans (Nat.le_succ _)),Polynomial.eval_finset_sum,
    Finset.sum_mul]
  have mean := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [nsmul_eq_mul,Polynomial.eval_finset_sum,eval_mul,eval_natCast,eval_X] at mean
  apply (mul_le_mul_left hn').mp
  rw [Finset.mul_sum,←mean]
  calc
    _ ≤ ∑ k ∈ Finset.Ico ⌈(n:ℝ)*a⌉₊ (n+1), (k:ℝ)*(bernsteinPolynomial ℝ n k).eval x := by
      apply sum_le_sum
      intro k hk
      have e := Nat.ceil_le.mp (mem_Ico.mp hk).1
      nlinarith [mul_nonneg (sub_nonneg.mpr e) (basis_nonneg n k x hx)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (basis_nonneg n k x hx))

theorem binTail_at_zero {n : ℕ} (hn : 0<n) {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    (binTail n a).eval 0 = 0 := by
  have h := binTail_markov hn ha ha1 (x:=0) (by norm_num)
  exact le_antisymm (by simpa using h) (binTail_range n ha1 (x:=0) (by norm_num)).1

#print axioms binTail_at_zero
#print axioms binTail_markov
#print axioms binTail_derivative_nonneg
#print axioms binTail_range
#print axioms binTail_limit
end CurvedKP.Planes
