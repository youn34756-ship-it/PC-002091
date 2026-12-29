import PC2091

open MeasureTheory
namespace BoxCount

/-- Both estimates on the complement of one null set, with a dimension bound.
Here d = n + 2. The exceptional set precedes the choice of scale and weights. -/
theorem pc2091Metric {n : ℕ} (hn : 2 ≤ n) :
    ∃ E : Set (Ratios (n+1)),
      E ⊆ {r | ∀ i, 0 < r i} ∧
      volume E = 0 ∧
      dimH E ≤ ENNReal.ofReal ((n : ℝ) + 1 - 1 / (1000 * ((n : ℝ) + 2))) ∧
      ∀ r : Ratios (n+1), (∀ i, 0 < r i) → r ∉ E →
        ∀ b : ℝ, 0 < b → boxResult (fun i => r i * b) b := by
  let E : Set (Ratios (n+1)) := {r | (∀ i, 0 < r i) ∧ ¬ arithmeticCondition r}
  have sub : E ⊆ {r | ¬ arithmeticCondition r} := fun _ h => h.2
  have null : volume {r : Ratios (n+1) | ¬ arithmeticCondition r} = 0 :=
    ae_iff.mp (arithmeticFull n)
  refine ⟨E, fun _ h => h.1, measure_mono_null sub null, ?_, ?_⟩
  · refine (dimH_mono sub).trans ((arithmeticDimension n).trans ?_)
    apply le_of_eq
    unfold exceptionalOrder block
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  · intro r hr he b hb
    have good : arithmeticCondition r := by
      by_contra bad
      exact he ⟨hr, bad⟩
    apply pc2091 hn (fun i => mul_pos (hr i) hb) hb
    have eq : ratios (fun i => r i * b) b = r := by
      funext i
      exact mul_div_cancel_right₀ _ hb.ne'
    rw [eq]
    exact good

#print axioms pc2091Metric
end BoxCount
