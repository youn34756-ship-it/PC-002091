import Enumeration

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a h R : ℝ} {f : ℝ → E} {z : ℕ → E}

theorem stepError (c : Continuous f) (u : 0≤h) {v : E}
    (d : ∀ t, |t-a|≤h → ‖f t-v‖≤R) :
    ‖(∫ t in a..a+h, f t) - h • v‖ ≤ R*h := by
  have e : (∫ _ in a..a+h, v)=h • v := by
    rw [intervalIntegral.integral_const,add_sub_cancel_left]
  rw [←e,←intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const]
  have p : a≤a+h := by linarith
  have q := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+h)
    (f:=fun t => f t-v) (C:=R) (by
      intro t ht
      rw [Set.uIoc_of_le p] at ht
      apply d
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2])
  simpa only [add_sub_cancel_left,abs_of_nonneg u] using q

theorem leftError (c : Continuous f) (u : 0≤h)
    (d : ∀ i : ℕ, ∀ t : ℝ, |t-(a+i*h)|≤h → ‖f t-z i‖≤R) (m : ℕ) :
    ‖(∫ t in a..a+m*h, f t) - ∑ i ∈ range m, h • z i‖ ≤ R*(m*h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul,one_mul,←add_assoc,←intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (μ:=volume) a (a+m*h)) (c.intervalIntegrable _ _),sum_range_succ,
      add_sub_add_comm,mul_add R]
    exact (norm_add_le _ _).trans (add_le_add ih (stepError c u (d m)))

#print axioms stepError
#print axioms leftError
end BoxCount
