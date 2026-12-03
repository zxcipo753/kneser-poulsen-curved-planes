import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Coordinate splitting and orthogonal alignment, adapted from the authors'
Euclidean Kneser–Poulsen proof (WallSlicing.lean). -/
noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal
namespace CurvedKP.Planes.Coordinates
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
def tail {m} (x : E (m+1)) : E m := (WithLp.equiv 2 _).symm (fun i => x i.succ)

def split (m : ℕ) : E (m+1) ≃ᵐ ℝ × E m :=
  ((EuclideanSpace.measurableEquiv (Fin (m+1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin m)).symm)

theorem split_preserving (m : ℕ) : MeasurePreserving (split m) := by
  exact ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin m)).symm).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (m+1))))

private theorem split_apply {m} (x : E (m+1)) : split m x = (x 0, tail x) := rfl

theorem inner_head_tail {m} (x y : E (m+1)) :
    (inner x y : ℝ) = x 0 * y 0 + inner (tail x) (tail y) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
  simp [tail, mul_comm]

theorem norm_sq_head_tail {m} (x : E (m+1)) :
    ‖x‖^2 = (x 0)^2 + ‖tail x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, pow_two] using inner_head_tail x x


theorem align_first {m} (v : E (m+1)) :
    ∃ R : E (m+1) ≃ₗᵢ[ℝ] E (m+1), R v = EuclideanSpace.single 0 ‖v‖ := by
  let w : E (m+1) := EuclideanSpace.single 0 ‖v‖
  exact ⟨(ℝ ∙ (v-w))ᗮ.reflection, Submodule.reflection_sub (by simp [w])⟩

#print axioms split_preserving
#print axioms inner_head_tail
#print axioms norm_sq_head_tail
#print axioms align_first
end CurvedKP.Planes.Coordinates
