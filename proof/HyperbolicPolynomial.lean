import HyperbolicMoments
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Metric Set Filter MvPolynomial
open scoped ENNReal Topology
namespace CurvedKP.Planes.Hyperbolic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private def delta (P Q : ι → H) (i j : ι) := lorentz (Q i) (Q j)-lorentz (P i) (P j)
private def diff (P Q : ι → H) (m : ι →₀ ℕ) := freq Q m ^ 2 - freq P m ^ 2
private def euler (i : ι) (p : MvPolynomial ι ℝ) := X i * pderiv i p
private def scale (u v : ℝ) := (2*π)^2/(u*v)
private def line (u v a b : ℝ) := exp (-(a*u+b*v))
private def coef (P Q : ι → H) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :=
  coeff m p * diff P Q m / (freq P m * freq Q m)

omit [DecidableEq ι] in
private theorem mon_eval (z : ι → ℝ) (m : ι →₀ ℕ) (c : ℝ) :
    eval z (monomial m c) = c*mon m z := by
  classical
  simp only [eval_monomial,mon,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
omit [DecidableEq ι] in
private theorem polynomial_eval (z : ι → ℝ) (p : MvPolynomial ι ℝ) :
    eval z p = ∑ m ∈ p.support, coeff m p * mon m z := by
  conv_lhs => rw [p.as_sum,map_sum]
  simp_rw [mon_eval]

omit [Fintype ι] [DecidableEq ι] in
private theorem nonzero_support {p : MvPolynomial ι ℝ} (h0 : coeff 0 p = 0)
    {m : ι →₀ ℕ} (hm : m ∈ p.support) : m ≠ 0 := by
  rintro rfl
  exact (MvPolynomial.mem_support_iff.mp hm) h0

omit [DecidableEq ι] in
private theorem diff_eq (P Q : ι → H) {m : ι →₀ ℕ} (hm : m≠0) :
    diff P Q m = ∑ i, ∑ j, delta P Q i j * (m i:ℝ)*(m j:ℝ) := by
  simp only [diff,frequency_square _ hm,←Finset.sum_sub_distrib,delta]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _; ring

omit [DecidableEq ι] in
private theorem euler_poly (p : MvPolynomial ι ℝ) (z : ι → ℝ) (i j : ι) :
    eval z (euler i (euler j p)) =
      ∑ m ∈ p.support, (m i:ℝ)*(m j:ℝ)*coeff m p*mon m z := by
  conv_lhs => rw [p.as_sum]
  simp only [euler,map_sum,Finset.mul_sum,X_mul_pderiv_monomial,map_nsmul,
    ← nsmul_eq_mul,smul_mul_assoc,mul_smul_comm,mon_eval]
  apply Finset.sum_congr rfl
  intro m _
  simp only [nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
private theorem endpoint (P : ι → H) (p : MvPolynomial ι ℝ) (h0 : coeff 0 p=0) :
    (∫ x, eval (sample P x) p ∂area) =
      ∑ m ∈ p.support, coeff m p * (2*π*(exp (-freq P m)/freq P m)) := by
  simp_rw [polynomial_eval,mon_sample]
  rw [integral_finset_sum _ (fun m hm => (wave_integrable P (nonzero_support h0 hm) zero_lt_one).const_mul _)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_const_mul,wave_integral P (nonzero_support h0 hm) zero_lt_one,one_mul]

omit [DecidableEq ι] in
private theorem mixed_mass (P Q : ι → H) {m : ι →₀ ℕ} (hm : m≠0) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a*b) * (∫ xy : H×H, mon m (hybrid P Q a b xy.1 xy.2) ∂area.prod area) =
      scale (freq P m) (freq Q m) * line (freq P m) (freq Q m) a b := by
  simp_rw [mon_hybrid]
  rw [integral_prod_mul (wave P m a) (wave Q m b),wave_integral P hm ha,wave_integral Q hm hb]
  unfold scale line
  rw [neg_add,exp_add]
  field_simp [ha.ne',hb.ne',(freq_pos P hm).ne',(freq_pos Q hm).ne']; ring

private theorem spatial_sign (P Q : ι → H) (p : MvPolynomial ι ℝ) (h0 : coeff 0 p=0)
    (ord : ∀ i j, 0≤delta P Q i j)
    (hess : ∀ z : ι → ℝ, (∀ i, z i ∈ Icc 0 1) → ∀ i j, i≠j → 0≤eval z (pderiv i (pderiv j p)))
    {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    0 ≤ ∑ m ∈ p.support, coef P Q p m * line (freq P m) (freq Q m) a b := by
  let Z := fun xy : H × H => hybrid P Q a b xy.1 xy.2
  have hZ (xy : H×H) (i : ι) : Z xy i ∈ Icc 0 1 := by
    refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    apply add_nonneg <;> apply mul_nonneg <;> first | assumption | linarith [one_le_lorentz (P i) xy.1,one_le_lorentz (Q i) xy.2]
  have pos (z : ι → ℝ) (hz : ∀ i, z i ∈ Icc 0 1) :
      0 ≤ ∑ m ∈ p.support, (coeff m p * diff P Q m)*mon m z := by
    have e : (∑ i, ∑ j, delta P Q i j * eval z (euler i (euler j p))) =
        ∑ m ∈ p.support, coeff m p * diff P Q m * mon m z := by
      simp only [euler_poly,Finset.mul_sum]
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=p.support)]
      apply Finset.sum_congr rfl
      intro m hm
      rw [diff_eq P Q (nonzero_support h0 hm)]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [←e]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i=j
    · subst j; simp [delta,lorentz_self]
    · apply mul_nonneg (ord i j)
      simp only [euler,pderiv_mul,pderiv_X_of_ne (Ne.symm hij),mul_zero,zero_mul,zero_add,add_zero,map_mul,eval_X]
      exact mul_nonneg (hz i).1 (mul_nonneg (hz j).1 (hess z hz i j hij))
  have kpos : 0 ≤ ∫ xy : H×H, ∑ m ∈ p.support, (coeff m p * diff P Q m)*mon m (Z xy) ∂area.prod area :=
    integral_nonneg (fun xy => pos _ (hZ xy))
  have integr (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      Integrable (fun xy : H×H => (coeff m p * diff P Q m)*mon m (Z xy)) (area.prod area) := by
    simp only [Z,mon_hybrid]
    exact ((wave_integrable P (nonzero_support h0 hm) ha).mul_prod
      (wave_integrable Q (nonzero_support h0 hm) hb)).const_mul _
  rw [integral_finset_sum _ integr] at kpos
  simp only [integral_const_mul,Z] at kpos
  have H := mul_nonneg (mul_nonneg ha.le hb.le) kpos
  apply nonneg_of_mul_nonneg_right (a:=(2*π)^2) _ (by positivity)
  rw [Finset.mul_sum] at H ⊢
  convert H using 1
  apply Finset.sum_congr rfl
  intro m hm
  have mm := mixed_mass P Q (nonzero_support h0 hm) ha hb
  dsimp only [scale,coef] at *
  linear_combination -(coeff m p * diff P Q m)*mm

/-- Polynomial comparison on the ordinary (infinite-area) hyperboloid.
The zero constant coefficient ensures integrability at infinity. -/
theorem hyperbolic_smooth_comparison (P Q : ι → H) (p : MvPolynomial ι ℝ)
    (h0 : coeff 0 p=0) (ord : ∀ i j, lorentz (P i) (P j) ≤ lorentz (Q i) (Q j))
    (hess : ∀ z : ι → ℝ, (∀ i, z i ∈ Icc 0 1) → ∀ i j, i≠j → 0≤eval z (pderiv i (pderiv j p))) :
    (∫ x, eval (sample Q x) p ∂area) ≤ ∫ x, eval (sample P x) p ∂area := by
  let u := freq P
  let v := freq Q
  let A := coef P Q p
  let f := fun m t => A m * exp ((u m-v m)*t-u m)
  let g := fun m t => A m * ((exp (-u m)+exp (-v m))*exp (-(u m+v m)*t))
  have positive := fun a b ha hb => spatial_sign P Q p h0 (fun i j => sub_nonneg.mpr (ord i j)) hess (a:=a) (b:=b) ha hb
  have mid : 0 ≤ ∫ t in (0:ℝ)..1, ∑ m ∈ p.support, f m t := by
    rw [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    convert positive (1-t) t (sub_pos.mpr ht.2) ht.1 using 1
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [f,A,u,v,line]
    congr 2
    ring
  have tail : 0 ≤ ∫ t in Ioi (0:ℝ), ∑ m ∈ p.support, g m t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have l := positive (1+t) t (by linarith [show 0<t from ht]) ht
    have r := positive t (1+t) ht (by linarith [show 0<t from ht])
    have eq (m) : g m t = A m*line (u m) (v m) (1+t) t + A m*line (u m) (v m) t (1+t) := by
      dsimp only [g,line]
      rw [add_mul,mul_add,←exp_add,←exp_add]
      congr 2 <;> congr 1 <;> ring
    simp_rw [eq,Finset.sum_add_distrib]
    exact add_nonneg l r
  have fi (m) : IntervalIntegrable (f m) volume 0 1 := (by unfold f; fun_prop : Continuous (f m)).intervalIntegrable _ _
  have gi (m) (hm : m∈p.support) : IntegrableOn (g m) (Ioi 0) := by
    have hu := freq_pos P (nonzero_support h0 hm)
    have hv := freq_pos Q (nonzero_support h0 hm)
    exact ((integrableOn_exp_mul_Ioi (a:=-(u m+v m)) (by dsimp [u,v]; linarith) 0).const_mul _).const_mul _
  rw [intervalIntegral.integral_finset_sum (fun i _ => fi i)] at mid
  rw [integral_finset_sum _ gi] at tail
  rw [endpoint P p h0,endpoint Q p h0]
  apply sub_nonneg.mp
  rw [←Finset.sum_sub_distrib]
  have eq (m) (hm : m∈p.support) :
      coeff m p*(2*π*(exp (-u m)/u m))-coeff m p*(2*π*(exp (-v m)/v m)) =
        π*((∫ t in (0:ℝ)..1, f m t) + ∫ t in Ioi (0:ℝ), g m t) := by
    dsimp only [f,g]
    rw [intervalIntegral.integral_const_mul,integral_const_mul]
    have id := CurvedKP.Planes.plane_kernel_identity (u m) (v m)
      (freq_pos P (nonzero_support h0 hm)) (freq_pos Q (nonzero_support h0 hm))
    change _ = π*((coeff m p*(v m^2-u m^2)/(u m*v m))*_ + (coeff m p*(v m^2-u m^2)/(u m*v m))*_)
    linear_combination 2*π*coeff m p*id
  change 0 ≤ ∑ m ∈ p.support, (coeff m p*(2*π*(exp (-u m)/u m))-coeff m p*(2*π*(exp (-v m)/v m)))
  rw [Finset.sum_congr rfl eq,←Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_nonneg pi_pos.le (add_nonneg mid tail)

#print axioms hyperbolic_smooth_comparison
end CurvedKP.Planes.Hyperbolic
