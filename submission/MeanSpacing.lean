import InfiniteExpansion

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open Asymptotics

variable {n : ℕ}

def quantitative (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) (c : ℂ) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℝ in atTop, ∀ L : ℝ, 1≤L → L≤M^n →
    ‖weightedCount y f ψ M L - terms f ψ M L c‖ ≤ C*countScale n M L

def critical (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) (c : ℂ) :=
  (fun M : ℝ => weightedCount y f ψ M (M^n) - terms f ψ M (M^n) c)
    =o[atTop] (fun M : ℝ => M^(n+2))

theorem meanSpacing {y : Ratios (n+2)} {f : Weight (n+2)} {ψ : Profile} {c : ℂ}
    (a : quantitative y f ψ c) : critical y f ψ c := by
  obtain ⟨C,_,h⟩ := a
  apply isLittleO_iff.mpr
  intro ε e
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).const_div_atTop C
  filter_upwards [h,t.eventually (gt_mem_nhds e),eventually_ge_atTop 1] with M j v m
  have p : 0<M := by linarith
  apply (j _ (one_le_pow₀ m) le_rfl).trans
  rw [countScale,escapePower,Real.rpow_sub p,Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0<M^(n+2))]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt (show C/M^((1:ℝ)/5)<ε from v))
    (by positivity : 0≤M^(n+2)))
  exact le_of_eq (by field_simp)

#print axioms meanSpacing
end BoxCount
