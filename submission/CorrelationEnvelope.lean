import PolarBound

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {y : Ratios d}

theorem correlationEnvelope {b : ℝ} (p : 0<b) (m : ∀ i, b≤y i) (f : Weight d) :
    ∃ C : ℝ, 0<C ∧ ∀ s : ℝ, ∀ v : Space d,
      ‖correlation (twist (boxQ y) s f) v‖ ≤ C*envelope (s • v) := by
  let k := decayOrder (Space d)
  obtain ⟨A,a,w⟩ := correlationBound f k
  obtain ⟨B,c,t⟩ := correlationTrivial f
  let D := 1/(4*b)
  have e : 0<D := by unfold D;positivity
  refine ⟨(A+B)*(1+D)^k,by positivity,?_⟩
  intro s v
  rw [envelope,←div_eq_mul_inv,le_div_iff₀ (by positivity),norm_smul,Real.norm_eq_abs]
  by_cases u : |s| * ‖v‖≤D
  · exact mul_le_mul ((t _ _ _).trans (le_add_of_nonneg_left a.le))
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity) (by positivity)
  have j := e.trans (lt_of_not_ge u)
  obtain ⟨h,r,l⟩ := polarBound p m v j
  rw [←div_div] at r
  have z : ‖h‖≤1 := r.trans ((div_le_one j).mpr (lt_of_not_ge u).le)
  have q : ‖h‖*(1+|s| * ‖v‖)≤1+D := by
    have i : ‖h‖ * (|s| * ‖v‖) ≤ D := (le_div_iff₀ j).mp r
    linarith
  apply (mul_le_mul_of_nonneg_right (w _ _ _ _ z l) (by positivity)).trans
  change A * ‖h‖^k * (1+|s| * ‖v‖)^k ≤ _
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul (le_add_of_nonneg_right c.le)
    (pow_le_pow_left₀ (by positivity) q k) (by positivity) (by positivity)

#print axioms correlationEnvelope
end BoxCount
