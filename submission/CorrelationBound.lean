import Correlation

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


theorem correlationBound (f : SchwartzMap E ℂ) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ Q : QuadraticPhase E, ∀ s : ℝ, ∀ v h : E,
      ‖h‖≤1 → (∀ x, beat Q s v (x+h) = -beat Q s v x) →
      ‖correlation (twist Q s f) v‖ ≤ C*‖h‖^k := by
  obtain ⟨C,c,w⟩ := deltaCrossBound f k
  refine ⟨C,c,?_⟩
  intro Q s v h a b
  have u := beatContinuous Q s v
  have p (x : E) : ‖beat Q s v x‖=1 := norm_phase _
  have t := (w h a v _ u p).2
  rw [flipIntegral f h v a _ u p b k,norm_mul,norm_pow,norm_neg] at t
  rw [beatIdentity]
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
    (by norm_num : 1≤‖(2:ℂ)‖))).trans t

theorem correlationTrivial (f : SchwartzMap E ℂ) :
    ∃ C : ℝ, 0<C ∧ ∀ Q : QuadraticPhase E, ∀ s : ℝ, ∀ v : E,
      ‖correlation (twist Q s f) v‖ ≤ C := by
  obtain ⟨C,c,w⟩ := deltaCrossBound f 0
  refine ⟨C,c,?_⟩
  intro Q s v
  rw [beatIdentity]
  simpa only [delta,pow_zero,mul_one] using
    (w 0 (by simp) v _ (beatContinuous Q s v) (fun x => norm_phase _)).2

#print axioms correlationBound
#print axioms correlationTrivial
end BoxCount
