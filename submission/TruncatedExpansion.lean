import MainTerms

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


def truncateAt (n : ℕ) (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile)
    (M L a : ℝ) :=
  ψ 0*((M:ℂ)^(n+2)*signIntegral f) +
    (M:ℂ)^(n+2)/L * ((M:ℂ)^n * truncatedVolume y f (𝓕 ψ) M L a)

theorem truncatedExpansion (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ L : ℝ, 0<L → L≤M^n →
      ‖weightedCount (sector x) f ψ M L -
        truncateAt n (sector x) f ψ M L (startTime l)‖ ≤ C*countScale n M L := by
  obtain ⟨A,a,v⟩ := signContribution hn f ψ
  obtain ⟨B,b,w⟩ := bulkContribution hn p g f ψ
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [w] with l j
  intro M lo hi L q r
  have m : 1≤M := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans lo
  rw [add_mul,truncateAt]
  apply le_trans _ (add_le_add (v M m L q r) (j M lo hi L q r))
  apply le_trans _ (norm_add_le _ _)
  exact le_of_eq (congrArg norm (by abel))

def normalize {b : ℝ} (p : 0<b) (ψ : Profile) : Profile :=
  SchwartzMap.compCLM ℂ ((b • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
    ⟨1,b⁻¹,fun x => by
      change ‖x‖ ≤ b⁻¹*(1+‖b*x‖)^1
      rw [pow_one,norm_mul,Real.norm_eq_abs b,abs_of_pos p,le_inv_mul_iff₀ p];linarith⟩ ψ

theorem physicalIdentity {b : ℝ} (p : 0<b) (x : Ratios (n+1)) (f : Weight (n+2))
    (ψ : Profile) (M L : ℝ) :
    weightedCount (Fin.cons b x) f ψ M L =
      weightedCount (sector (ratios x b)) f (normalize p ψ) M L := by
  apply tsum_congr
  intro z
  have u : linearForm (Fin.cons b x) z = b * linearForm (sector (ratios x b)) z := by
    rw [linearForm,linearForm,mul_sum]
    apply sum_congr rfl
    intro i _
    cases i using Fin.cases with
    | zero => simp [sector]
    | succ i => simp [sector,ratios];field_simp
  rw [u,mul_left_comm L b]
  rfl

#print axioms truncatedExpansion
#print axioms physicalIdentity
end BoxCount
