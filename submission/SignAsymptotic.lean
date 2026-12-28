import GraphWeight

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d : ℕ} {M : ℝ}


def signIntegral (f : Weight d) := ∑ σ : Sign d, ∫ x, f (graphMap σ x)

theorem signAsymptotic (f : Weight (d+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M →
      ‖signCount f M - (M:ℂ)^(d+1)*signIntegral f‖ ≤ C*M^d := by
  obtain ⟨A,a,v⟩ := tagBound f
  choose B b w using graphQuadrature f
  refine ⟨∑ σ, (A+B σ),sum_pos (fun σ _ => add_pos a (b σ)) univ_nonempty,?_⟩
  intro M h
  rw [signPartition f (by linarith : 0<M),signIntegral,mul_sum,←sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro σ _
  rw [add_mul]
  apply le_trans _ (add_le_add (v M h σ) (w σ M h))
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

#print axioms signAsymptotic
end BoxCount
