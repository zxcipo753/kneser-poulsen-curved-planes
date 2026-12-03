import HyperbolicLimits
import HyperbolicChart

noncomputable section
open Real MeasureTheory Set Metric Filter UpperHalfPlane
open scoped UpperHalfPlane ENNReal
namespace CurvedKP.Planes.Hyperbolic
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩

/-- Expansion of any finite labeled family of closed metric balls in the Poincaré half-plane.
Area is the ordinary Poincaré area dx dy / y². The statement uses extended nonnegative
reals, including the whole-plane intersection of an empty family. -/
theorem hyperbolic_two_kneser_poulsen {ι : Type*} [Fintype ι] (P Q : ι → ℍ) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (expands : ∀ i j, dist (P i) (P j) ≤ dist (Q i) (Q j)) :
    upperArea (⋃ i, closedBall (P i) (r i)) ≤ upperArea (⋃ i, closedBall (Q i) (r i)) ∧
    upperArea (⋂ i, closedBall (Q i) (r i)) ≤ upperArea (⋂ i, closedBall (P i) (r i)) := by
  let a := fun i => exp (-cosh (r i))
  have h := hyperbolic_thresholds (fromUpper ∘ P) (fromUpper ∘ Q) a (fun i =>
    ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (cosh_pos _).le)⟩)
    (fun i j => by simp only [Function.comp_apply,lorentz,upper_lorentz]
                   exact cosh_le_cosh.mpr (by simpa [abs_of_nonneg dist_nonneg] using expands i j))
  have eq (R : ι → ℍ) (x : ℍ) (i : ι) :
      a i ≤ sample (fromUpper ∘ R) (fromUpper x) i ↔ x ∈ closedBall (R i) (r i) := by
    simp only [a,sample,lorentz,Function.comp_apply,upper_lorentz,exp_le_exp,neg_le_neg_iff,
      cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_nonneg (hr i),mem_closedBall,dist_comm (R i) x]
  have cv (R : ι → ℍ) (i : ι) : Continuous (fun x => sample (fromUpper ∘ R) x i) := by
    unfold sample lorentz pairing; fun_prop
  have u (R : ι → ℍ) : area {x | ∃ i, a i≤sample (fromUpper ∘ R) x i} =
      upperArea (⋃ i, closedBall (R i) (r i)) := by
    rw [←fromUpper_preserving.measure_preimage]
    · congr 1; ext x; simp only [mem_preimage,mem_setOf_eq,eq,mem_iUnion]
    · rw [setOf_exists]
      exact (MeasurableSet.iUnion fun i => measurableSet_le measurable_const (cv R i).measurable).nullMeasurableSet
  have v (R : ι → ℍ) : area {x | ∀ i, a i≤sample (fromUpper ∘ R) x i} =
      upperArea (⋂ i, closedBall (R i) (r i)) := by
    rw [←fromUpper_preserving.measure_preimage]
    · congr 1; ext x; simp only [mem_preimage,mem_setOf_eq,eq,mem_iInter]
    · rw [setOf_forall]
      exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (cv R i).measurable).nullMeasurableSet
  rwa [u,u,v,v] at h

#print axioms hyperbolic_two_kneser_poulsen
end CurvedKP.Planes.Hyperbolic
