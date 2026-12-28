import CrudeLattice

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


def integrand (y : Ratios d) (f : Weight d) (ψ : Profile) (M L t : ℝ) :=
  ψ (t/L) * (theta y f M false t - diagMean f M)

theorem integrandCont (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 0<M) (L : ℝ) :
    Continuous (integrand y f ψ M L) :=
  (ψ.continuous.comp (continuous_id.div_const _)).mul
    ((thetaCont y f p false).sub continuous_const)

theorem integrandInt (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 1≤M) (q : 0<L) :
    Integrable (integrand y f ψ M L) := by
  obtain ⟨C,_,v⟩ := thetaBound f
  exact productIntegrable ψ q ((thetaCont y f (by linarith) false).sub continuous_const)
    (fun t => (v M p y false t).2)

theorem countCentered (y : Ratios d) (f : Weight d) (ψ : Profile) (p : 1≤M) (q : 0<L) :
    weightedCount y f ψ M L - ψ 0 * signCount f M =
      (M:ℂ)^d/L * ∫ t, integrand y f (𝓕 ψ) M L t := by
  obtain ⟨C,_,v⟩ := thetaBound f
  have m : 0<M := by linarith
  have h := productIntegrable (𝓕 ψ) q (thetaCont y f m false) (fun t => (v M p y false t).1)
  have k := (profileIntegrable (𝓕 ψ) q).mul_const (diagMean f M)
  unfold integrand
  simp_rw [mul_sub]
  rw [integral_sub h k,countIntegral y f ψ m q,integral_mul_const,profileMean ψ q]
  rw [diagMean,signCount]
  rw [inv_pow]
  have m' : (M:ℂ)≠0 := by exact_mod_cast m.ne'
  have l' : (L:ℂ)≠0 := by exact_mod_cast q.ne'
  field_simp

theorem outerWeight (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ c : ℝ, c≠0 → ∀ rev : Bool,
      ‖∫ t in startTime l..upperTime n l, ψ (c*t) *
        (theta (sector x) f M rev t - diagMean f M)‖ ≤ C*escapePower n (2^l) := by
  obtain ⟨A,a,i⟩ := schwartzPrimitive hn p g f
  obtain ⟨B,b,j⟩ := primitiveWeight ψ
  refine ⟨B*A,by positivity,?_⟩
  filter_upwards [i] with l w
  intro M lo hi c hc rev
  have m : 0<M := lt_of_lt_of_le (by positivity) lo
  have u : 1≤upperTime n l := one_le_pow₀ (by norm_num)
  rw [mul_assoc]
  exact j c hc _ _ _ ((earlyTimes n l).2.1.trans u) (by unfold escapePower;positivity)
    _ ((thetaCont _ _ m rev).sub continuous_const) (fun t h => w M lo hi rev t h.1 h.2)

#print axioms integrandCont
#print axioms integrandInt
#print axioms countCentered
#print axioms outerWeight
end BoxCount
