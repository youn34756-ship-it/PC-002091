import PolarShift

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {y : Ratios d} {b s : ℝ}

theorem radiusLower (p : 0<b) (m : ∀ i, b≤y i) (v : Space d) :
    b*‖v‖^2 ≤ radiusSum y v := by
  have e (i : Fin d) (_ : i∈univ) : 0≤y i*((v i).1^2+(v i).2^2) :=
    mul_nonneg (p.le.trans (m i)) (by positivity)
  have a : 0≤radiusSum y v := sum_nonneg e
  rw [mul_comm,←le_div_iff₀ p,←Real.le_sqrt (norm_nonneg _) (by positivity)]
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),le_div_iff₀ p,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_trans _ (single_le_sum e (mem_univ i))
  rw [mul_comm]
  apply mul_le_mul (m i) _ (by positivity) (p.le.trans (m i))
  rcases le_total |(v i).1| |(v i).2| with j|j
  · rw [max_eq_right j,sq_abs];nlinarith
  · rw [max_eq_left j,sq_abs];nlinarith

theorem polarBound (p : 0<b) (m : ∀ i, b≤y i) (v : Space d) (j : 0< |s| *‖v‖) :
    ∃ h, ‖h‖ ≤ 1/(4*b*(|s| *‖v‖)) ∧
      ∀ x, beat (boxQ y) s v (x+h) = -beat (boxQ y) s v x := by
  have t : 0< |s| := pos_of_mul_pos_left j (norm_nonneg _)
  have u : 0<‖v‖ := pos_of_mul_pos_right j (abs_nonneg _)
  have w := radiusLower p m v
  have z : 0<radiusSum y v := lt_of_lt_of_le (by positivity) w
  refine ⟨_,?_,polarFlip y v (abs_pos.mp t) z.ne'⟩
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_one,abs_mul,abs_mul,abs_of_pos z,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply (mul_le_mul_of_nonneg_left (reflectNorm v) (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left w t.le]

#print axioms radiusLower
#print axioms polarBound
end BoxCount
