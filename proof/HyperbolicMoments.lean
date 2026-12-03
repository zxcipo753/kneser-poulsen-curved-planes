import HyperbolicArea
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
open Real MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace CurvedKP.Planes.Hyperbolic
instance : SigmaFinite area := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
@[fun_prop] theorem timeCoord_continuous : Continuous timeCoord := by unfold timeCoord; fun_prop
theorem norm_lt_timeCoord (x : H) : ‖x‖ < timeCoord x := by
  unfold timeCoord
  rw [Real.lt_sqrt (norm_nonneg _)]
  linarith
def lorentz (p x : H) := pairing (timeCoord p) p x
theorem lorentz_self (x : H) : lorentz x x = 1 := by
  simp only [lorentz,pairing,real_inner_self_eq_norm_sq,←sq,timeCoord,sq_sqrt (by positivity : 0≤1+‖x‖^2)]
  ring
theorem one_le_lorentz (p x : H) : 1 ≤ lorentz p x := by
  have h : 1+‖p‖*‖x‖ ≤ timeCoord p * timeCoord x := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg ((norm_lt_timeCoord p).le.trans' (norm_nonneg _))
      ((norm_lt_timeCoord x).le.trans' (norm_nonneg _)))).mp
    rw [mul_pow,timeCoord,timeCoord,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖p‖-‖x‖)]
  change 1 ≤ timeCoord p*timeCoord x-inner p x
  linarith [real_inner_le_norm p x]

variable {ι : Type*} [Fintype ι]
def sample (P : ι → H) (x : H) (i : ι) := exp (-lorentz (P i) x)
def mon (m : ι →₀ ℕ) (z : ι → ℝ) := ∏ i, z i ^ m i
def temporal (P : ι → H) (m : ι →₀ ℕ) := ∑ i, (m i:ℝ)*timeCoord (P i)
def spatial (P : ι → H) (m : ι →₀ ℕ) : H := ∑ i, (m i:ℝ) • P i
def freq (P : ι → H) (m : ι →₀ ℕ) := mass (temporal P m) (spatial P m)
def hybrid (P Q : ι → H) (a b : ℝ) (x y : H) (i : ι) :=
  exp (-(a*lorentz (P i) x + b*lorentz (Q i) y))

theorem freq_future (P : ι → H) {m : ι →₀ ℕ} (hm : m≠0) : ‖spatial P m‖ < temporal P m := by
  classical
  have some : ∃ j, m j ≠ 0 := by
    by_contra! bad
    exact hm (Finsupp.ext (fun i => by simp [bad]))
  obtain ⟨j,hj⟩ := some
  calc
    _ ≤ ∑ i, ‖(m i:ℝ) • P i‖ := norm_sum_le _ _
    _ = ∑ i, (m i:ℝ)*‖P i‖ := by simp only [norm_smul,Real.norm_natCast]
    _ < _ := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (norm_lt_timeCoord _).le (Nat.cast_nonneg _))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (norm_lt_timeCoord _) (by exact_mod_cast Nat.pos_of_ne_zero hj)⟩

theorem freq_pos (P : ι → H) {m : ι →₀ ℕ} (hm : m≠0) : 0<freq P m := by
  have h := freq_future P hm
  exact sqrt_pos.mpr (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.le)).mpr h))

private theorem contraction_sum (P : ι → H) (m : ι →₀ ℕ) (x : H) :
    ∑ i, (m i:ℝ)*lorentz (P i) x = pairing (temporal P m) (spatial P m) x := by
  simp only [lorentz,pairing,temporal,spatial,sum_inner,real_inner_smul_left,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def wave (P : ι → H) (m : ι →₀ ℕ) (a : ℝ) (x : H) := exp (-a*pairing (temporal P m) (spatial P m) x)
theorem wave_integral (P : ι → H) {m : ι →₀ ℕ} (hm : m≠0) {a : ℝ} (ha : 0<a) :
    (∫ x, wave P m a x ∂area) = 2*π*(exp (-(a*freq P m))/(a*freq P m)) := by
  let b := spatial P m
  let t := temporal P m
  have h := freq_future P hm
  have h' : ‖a • b‖ < a*t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]; exact mul_lt_mul_of_pos_left h ha
  have mp : mass (a*t) (a • b) = a*freq P m := by
    simp only [freq,mass,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
    rw [←mul_sub,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  rw [←mp,←hyperboloid_laplace _ _ h']
  congr 1
  funext x
  unfold wave pairing
  rw [real_inner_smul_left]
  dsimp only [t,b]
  congr 1; ring

theorem wave_integrable (P : ι → H) {m : ι →₀ ℕ} (hm : m≠0) {a : ℝ} (ha : 0<a) :
    Integrable (wave P m a) area := by
  by_contra notInt
  have e := wave_integral P hm ha
  rw [integral_undef notInt] at e
  have := freq_pos P hm
  have pos : 0 < 2*π*(exp (-(a*freq P m))/(a*freq P m)) := by positivity
  linarith

theorem mon_sample (P : ι → H) (m : ι →₀ ℕ) (x : H) : mon m (sample P x) = wave P m 1 x := by
  simp only [mon,sample,wave,←Real.exp_nat_mul,←Real.exp_sum,←contraction_sum]
  congr 1
  simp [mul_neg,Finset.sum_neg_distrib]

theorem mon_hybrid (P Q : ι → H) (m : ι →₀ ℕ) (a b : ℝ) (x y : H) :
    mon m (hybrid P Q a b x y) = wave P m a x * wave Q m b y := by
  simp only [mon,hybrid,wave,←Real.exp_nat_mul,←Real.exp_sum,←Real.exp_add,←contraction_sum,
    Finset.mul_sum,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _; ring

theorem frequency_square (P : ι → H) {m : ι →₀ ℕ} (hm : m≠0) :
    freq P m ^ 2 = ∑ i, ∑ j, (m i:ℝ)*(m j:ℝ)*lorentz (P i) (P j) := by
  have h := freq_future P hm
  rw [freq,mass,sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h.le)).mpr h.le)),
    ←real_inner_self_eq_norm_sq]
  simp only [temporal,spatial,lorentz,pairing,pow_two,Finset.sum_mul,Finset.mul_sum,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (P j) (P i)]
  ring

#print axioms timeCoord_continuous
#print axioms norm_lt_timeCoord
#print axioms lorentz_self
#print axioms one_le_lorentz
#print axioms freq_future
#print axioms freq_pos
#print axioms wave_integral
#print axioms wave_integrable
#print axioms mon_sample
#print axioms mon_hybrid
#print axioms frequency_square
end CurvedKP.Planes.Hyperbolic
