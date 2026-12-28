import BoxOrbit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open Asymptotics

variable {n : ℕ} {y : Ratios (n+2)} {f : Weight (n+2)} {ψ : Profile}

def leading (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) :=
  ψ 0 * signIntegral f + (∫ t, ψ t) * coneDensity y f

def criticalError (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) (M : ℝ) :=
  weightedCount y f ψ M (M^n) - (M:ℂ)^(n+2)*leading y f ψ

def powerLaw (y : Ratios (n+2)) (f : Weight (n+2)) (ψ : Profile) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℝ in atTop, ∀ L : ℝ, 1≤L → L≤M^n →
    ‖weightedCount y f ψ M L -
      (ψ 0*(M:ℂ)^(n+2)*signIntegral f +
        (M:ℂ)^(2*(n+2)-2)/L*(∫ t, ψ t)*coneDensity y f)‖ ≤
      C*M^((2:ℝ)*(n+2)-2-1/5)/L

theorem exactPower (j : quantitative y f ψ (coneDensity y f)) : powerLaw y f ψ := by
  obtain ⟨C,p,t⟩ := j
  refine ⟨C,p,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with M e m
  intro L q r
  apply (e L q r).trans
  rw [countScale,escapePower,show (2:ℝ)*(n+2)-2-1/5=(↑(n+2:ℕ):ℝ)+(n-1/5) by push_cast;ring,
    Real.rpow_add m,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem criticalLittle (j : quantitative y f ψ (coneDensity y f)) :
    criticalError y f ψ =o[atTop] (fun M : ℝ => M^(n+2)) := by
  apply isLittleO_iff.mpr
  intro ε e
  filter_upwards [isLittleO_iff.mp (meanSpacing j) e,eventually_gt_atTop 0] with M h m
  have u : terms f ψ M (M^n) (coneDensity y f)=(M:ℂ)^(n+2)*leading y f ψ := by
    rw [terms,leading,show 2*(n+2)-2=n+2+n by omega,pow_add _ (n+2) n,Complex.ofReal_pow,
      mul_div_cancel_right₀ _ (by exact_mod_cast (pow_pos m n).ne')]
    ring
  rw [criticalError,←u]
  exact h

theorem signsInt (f : Weight (n+2)) (σ : Sign (n+2)) :
    Integrable (fun x => f (graphMap σ x)) := by
  exact (graphWeight σ f).integrable

#print axioms exactPower
#print axioms criticalLittle
#print axioms signsInt
end BoxCount
