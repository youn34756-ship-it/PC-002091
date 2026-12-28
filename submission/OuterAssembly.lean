import DiagonalOverlap

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem splitLine (h : ℝ → ℂ) (hc : Continuous h) (hi : Integrable h)
    (a : ℝ) (p : 0≤T) :
    (∫ t, h t) - (∫ t in -a..a, h t) =
      ((∫ t in a..T, h (-t)) + (∫ t in a..T, h t)) +
        ∫ t in (Set.Ioc (-T) T)ᶜ, h t := by
  have w := integral_add_compl (s:=Set.Ioc (-T) T) measurableSet_Ioc hi
  rw [←intervalIntegral.integral_of_le (by linarith : -T≤T)] at w
  have e (u v z : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable u v (μ:=volume)) (hc.intervalIntegrable v z)
  rw [←w,intervalIntegral.integral_comp_neg,←e (-T) a T,←e (-T) (-a) a]
  abel

theorem reflected (y : Ratios d) (f : Weight d) (ψ : Profile) (M L t : ℝ) :
    integrand y f ψ M L (-t) = ψ ((-L⁻¹)*t) * (theta y f M true t - diagMean f M) := by
  rw [integrand,show -t/L=(-L⁻¹)*t by ring]
  rfl

theorem outerError (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ L : ℝ, 0<L → L≤M^n →
      ‖(∫ t, integrand (sector x) f ψ M L t) -
        (∫ t in -startTime l..startTime l, integrand (sector x) f ψ M L t)‖ ≤
        C*escapePower n (2^l) := by
  obtain ⟨A,a,i⟩ := outerWeight hn p g f ψ
  obtain ⟨B,b,j⟩ := outerTail n (sector x) f ψ
  refine ⟨2*A+B,by positivity,?_⟩
  filter_upwards [i,scaleRange n (by norm_num : (0:ℝ)<1)] with l w v
  intro M lo hi L q r
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have m := h.trans lo
  have u : longLimit n M ≤ upperTime n l := by simpa using (v M lo hi).2
  rw [splitLine _ (integrandCont _ _ _ (by linarith) _) (integrandInt _ _ _ m q) _
    (by unfold upperTime;positivity : 0≤upperTime n l)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (j M m L q r _ u)).trans
  simp_rw [reflected]
  have e : (fun t => integrand (sector x) f ψ M L t) = fun t =>
      ψ (L⁻¹*t)*(theta (sector x) f M false t - diagMean f M) := by
    funext t;rw [integrand,show t/L=L⁻¹*t by ring]
  rw [show integrand (sector x) f ψ M L = _ from e]
  apply (add_le_add_left (add_le_add
    (w M lo hi _ (neg_ne_zero.mpr (inv_ne_zero q.ne')) true)
    (w M lo hi _ (inv_ne_zero q.ne') false)) B).trans
  linarith only [le_mul_of_one_le_right b.le (powerUnit hn h)]

#print axioms splitLine
#print axioms reflected
#print axioms outerError
end BoxCount
