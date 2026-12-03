import SphereTwoPolynomial

noncomputable section
open MvPolynomial MeasureTheory
open scoped BigOperators
namespace CurvedKP.Planes
variable {ι : Type*} [DecidableEq ι]

private def liftFactor (k : ι) (g : Polynomial ℝ) : Poly ι := g.eval₂ C (X k)
private def differentiated (g : ι → Polynomial ℝ) (i k : ι) := if i=k then (g k).derivative else g k
private def factors (s : Finset ι) (g : ι → Polynomial ℝ) : Poly ι := ∏ k ∈ s, liftFactor k (g k)

omit [DecidableEq ι] in
private theorem lift_eval (k : ι) (z : ι → ℝ) (g : Polynomial ℝ) :
    eval z (liftFactor k g) = g.eval (z k) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simpa [liftFactor,Polynomial.eval₂_add,Polynomial.eval_add] using congrArg₂ (·+·) hp hq
  | monomial n b => simp [liftFactor,Polynomial.eval₂_monomial,Polynomial.eval_monomial]

private theorem lift_deriv (i k : ι) (g : Polynomial ℝ) :
    pderiv i (liftFactor k g) = if i=k then liftFactor k g.derivative else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    by_cases h : i=k <;> simp_all [liftFactor,Polynomial.eval₂_add,Polynomial.derivative_add]
  | monomial n b =>
    by_cases h : i=k
    · subst k
      simp [liftFactor,Polynomial.eval₂_monomial,Polynomial.derivative_monomial,
        pderiv_C_mul,pderiv_pow]
      ring
    · simp [liftFactor,Polynomial.eval₂_monomial,pderiv_C_mul,pderiv_pow,
        pderiv_X_of_ne (Ne.symm h),h]

private theorem factors_deriv (s : Finset ι) (g : ι → Polynomial ℝ) (i : ι) :
    pderiv i (factors s g) = if i∈s then factors s (differentiated g i) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [factors,pderiv_one]
  | @insert k s hk ih =>
    have ins (v : ι → Polynomial ℝ) : factors (insert k s) v = liftFactor k (v k)*factors s v := by
      simp [factors,hk]
    rw [ins,pderiv_mul,lift_deriv,ih]
    by_cases h : i=k
    · subst k
      have eq : factors s (differentiated g i) = factors s g := Finset.prod_congr rfl
        (fun j hj => by simp [differentiated,show i≠j from (fun e => hk (e ▸ hj))])
      simp [hk,ins,differentiated,eq]
    · by_cases h' : i∈s <;> simp [h,h',ins,differentiated,Ne.symm h]

variable [Fintype ι]
/-- Products of nonnegative increasing one-variable polynomials satisfy spherical comparison. -/
theorem sphere_product_comparison (P Q : ι → Sky) (g : ι → Polynomial ℝ)
    (ord : ∀ i j, 0 ≤ gramDiff P Q i j)
    (pos : ∀ i t, |t| ≤ 1 → 0 ≤ (g i).eval t)
    (inc : ∀ i t, |t| ≤ 1 → 0 ≤ (g i).derivative.eval t) :
    (∫ x, ∏ i, (g i).eval (reading Q x i) ∂uniform) ≤ ∫ x, ∏ i, (g i).eval (reading P x i) ∂uniform := by
  have h := spherical_smooth_comparison P Q (factors Finset.univ g) ord
  simp only [factors,map_prod,lift_eval] at h ⊢
  apply h
  intro z hz i j hij
  change 0 ≤ eval z (pderiv i (pderiv j (factors Finset.univ g)))
  rw [factors_deriv,if_pos (Finset.mem_univ j),factors_deriv,if_pos (Finset.mem_univ i)]
  simp only [factors,map_prod,lift_eval]
  apply Finset.prod_nonneg
  intro k _
  by_cases hik : i=k
  · subst k; simp [differentiated,Ne.symm hij,inc _ _ (hz _)]
  · by_cases hjk : j=k
    · subst k; simp [differentiated,hik,inc _ _ (hz _)]
    · simp [differentiated,hik,hjk,pos _ _ (hz _)]

def productPoly (g : ι → Polynomial ℝ) : Poly ι := factors Finset.univ g

omit [DecidableEq ι] in
theorem productPoly_eval (g : ι → Polynomial ℝ) (z : ι → ℝ) :
    eval z (productPoly g) = ∏ i, (g i).eval (z i) := by simp [productPoly,factors,lift_eval]

/-- Off the diagonal the product Hessian differentiates each selected factor exactly once. -/
theorem productPoly_mixed (g : ι → Polynomial ℝ) (z : ι → ℝ) (i j : ι) (hij : i≠j) :
    eval z (pderiv i (pderiv j (productPoly g))) =
      (g i).derivative.eval (z i) * (g j).derivative.eval (z j) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (g k).eval (z k) := by
  classical
  unfold productPoly
  rw [factors_deriv,if_pos (Finset.mem_univ j),factors_deriv,if_pos (Finset.mem_univ i)]
  simp only [factors,map_prod,lift_eval]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩)]
  simp only [differentiated,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  have h := Finset.mem_erase.mp hk
  simp [h.1.symm,(Finset.mem_erase.mp h.2).1.symm]

#print axioms productPoly_eval
#print axioms productPoly_mixed
#print axioms sphere_product_comparison
end CurvedKP.Planes
