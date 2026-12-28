import CorrelationBound

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ}

def reflectedVector (v : Space d) : Space d := fun i => ((v i).1,-(v i).2)

def radiusSum (y : Ratios d) (v : Space d) :=
  ∑ i, y i * ((v i).1^2 + (v i).2^2)

theorem reflectNorm (v : Space d) : ‖reflectedVector v‖≤‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simpa only [Prod.norm_def,reflectedVector,norm_neg] using norm_le_pi_norm v i

theorem polarDiff (y : Ratios d) (v x : Space d) (a : ℝ) :
    (boxQ y).value (x+a • reflectedVector v+v) - (boxQ y).value (x+a • reflectedVector v) =
      (boxQ y).value (x+v) - (boxQ y).value x + 2*a*radiusSum y v := by
  simp only [boxQ,radiusSum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [reflectedVector]
  ring

theorem phaseHalf : phase (1/2) = -1 := by
  rw [phase,←Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem polarFlip (y : Ratios d) (v : Space d) {s : ℝ} (p : s≠0) (q : radiusSum y v≠0)
    (x : Space d) :
    beat (boxQ y) s v (x+(1/(4*s*radiusSum y v)) • reflectedVector v) =
      -beat (boxQ y) s v x := by
  rw [beat,polarDiff,mul_add,show s*(2*(1/(4*s*radiusSum y v))*radiusSum y v)=1/2 by field_simp;norm_num,
    phase_add,phaseHalf,mul_neg_one]
  rfl

#print axioms reflectNorm
#print axioms polarDiff
#print axioms phaseHalf
#print axioms polarFlip
end BoxCount
