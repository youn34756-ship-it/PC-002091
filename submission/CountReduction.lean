import OuterAssembly

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


def center (y : Ratios d) (f : Weight d) (ψ : Profile) (M L a : ℝ) :=
  ∫ t in -a..a, ψ (t/L) * theta y f M false t

theorem centerSplit (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 0<M) (L a : ℝ) :
    (∫ t in -a..a, integrand y f ψ M L t) = center y f ψ M L a -
      ∫ t in -a..a, ψ (t/L)*diagMean f M := by
  have c : Continuous (fun t : ℝ => ψ (t/L)) := ψ.continuous.comp (continuous_id.div_const _)
  simp only [integrand,center,mul_sub]
  exact intervalIntegral.integral_sub ((c.mul (thetaCont _ _ p _)).intervalIntegrable _ _)
    ((c.mul continuous_const).intervalIntegrable _ _)

theorem countReduction (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ L : ℝ, 0<L → L≤M^n →
      ‖weightedCount (sector x) f ψ M L - ψ 0 * signCount f M -
        (M:ℂ)^(n+2)/L * center (sector x) f (𝓕 ψ) M L (startTime l)‖ ≤
        M^(n+2)/L * (C*escapePower n M) := by
  obtain ⟨A,a,i⟩ := outerError hn p g f (𝓕 ψ)
  obtain ⟨B,b,j⟩ := overlapCost hn f (𝓕 ψ)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [i] with l w
  intro M lo hi L q r
  have m : 1≤M := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans lo
  have h : 0<M := by linarith
  have e := w M lo hi L q r
  rw [centerSplit _ _ _ h,sub_sub_eq_add_sub,add_sub_right_comm] at e
  rw [countCentered _ _ _ m q,←mul_sub,norm_mul,norm_div,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h,abs_of_pos q]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have v : escapePower n (2^l) ≤ escapePower n M := by
    have t : (2:ℝ)≤n := by exact_mod_cast hn
    exact Real.rpow_le_rpow (by positivity) lo (by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left v (by positivity : 0≤A+B))
  rw [add_mul]
  apply le_trans _ (add_le_add e (j l M lo hi L))
  simpa using norm_sub_le
    ((∫ t, integrand (sector x) f (𝓕 ψ) M L t) -
       center (sector x) f (𝓕 ψ) M L (startTime l) +
       (∫ t in -startTime l..startTime l, 𝓕 ψ (t/L)*diagMean f M))
    (∫ t in -startTime l..startTime l, 𝓕 ψ (t/L)*diagMean f M)

#print axioms centerSplit
#print axioms countReduction
end BoxCount
