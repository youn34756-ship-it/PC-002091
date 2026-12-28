import OuterTail

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem axisSumNorm (R : ℕ) :
    (∑ z ∈ squarePairs R, ‖onAxis z‖) ≤ 2*(2*(R:ℝ)+1) := by
  simp only [onAxis,apply_ite norm,norm_one,norm_zero,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast zeroModes R

theorem diagSumNorm (d R : ℕ) :
    (∑ z ∈ sites d R, ‖diagonal z‖) ≤ (2*(2*(R:ℝ)+1))^d := by
  have e := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (axisSumNorm R) d
  rw [←show (∏ _ : Fin d, ∑ z ∈ squarePairs R, ‖onAxis z‖) =
      (∑ z ∈ squarePairs R, ‖onAxis z‖)^d by simp,prod_univ_sum] at e
  simpa only [sites,diagProduct,norm_prod] using e

theorem diagBox (n : ℕ) (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ M : ℝ, N≤M →
      ‖arraySum (radius N (smallExponent (n+2))) (sample f M) diagonal‖ ≤
        C*M^(n+2)*N^((1:ℝ)/1000) := by
  obtain ⟨A,a,u⟩ := schwartzDecay f 0
  refine ⟨A*10^(n+2),by positivity,?_⟩
  intro N h M lo
  let R := radius N (smallExponent (n+2))
  have p : 0<N := by linarith
  have s := (radiusBounds h (exponentRange n).1 (exponentRange n).2).2.2.2.2.1
  have v : 2*(2*(R:ℝ)+1) ≤ 10*M*N^smallExponent (n+2) := by
    have e := mul_le_mul_of_nonneg_right lo (by positivity : 0≤N^smallExponent (n+2))
    unfold R;linarith
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=A * ∑ z ∈ sites (n+2) R, ‖diagonal z‖)
  · rw [mul_sum]
    apply sum_le_sum
    intro z _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [sample] using u (atScale M z)) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left ((diagSumNorm (n+2) R).trans
    (pow_le_pow_left₀ (by positivity) v _)) a.le).trans
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast p.le,
    show smallExponent (n+2)*↑(n+2:ℕ)=(1:ℝ)/1000 by unfold smallExponent;field_simp]
  exact le_of_eq (by ring)

#print axioms axisSumNorm
#print axioms diagSumNorm
#print axioms diagBox
end BoxCount
