import OscillatoryCenter

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


def countScale (n : ℕ) (M L : ℝ) := M^(n+2)/L * escapePower n M

theorem signCostScale (hn : 2≤n) (h : 1≤M) (q : 0<L) (r : L≤M^n) :
    M^(n+1)≤countScale n M L := by
  have m : 0<M := by linarith
  have t : (2:ℝ)≤n := by exact_mod_cast hn
  have e : M^n≤M*escapePower n M := by
    unfold escapePower
    rw [←Real.rpow_natCast,show M*M^((n:ℝ)-1/5) = M^((1:ℝ)+(n-1/5)) by rw [Real.rpow_add m,Real.rpow_one]]
    apply Real.rpow_le_rpow_of_exponent_le h
    linarith
  rw [countScale,div_mul_eq_mul_div,le_div_iff₀ q,pow_succ M (n+1),mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.trans e) (by positivity)

theorem signContribution (hn : 2≤n) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → ∀ L : ℝ, 0<L → L≤M^n →
      ‖ψ 0*signCount f M - ψ 0*((M:ℂ)^(n+2)*signIntegral f)‖ ≤ C*countScale n M L := by
  obtain ⟨A,p,v⟩ := signAsymptotic f
  refine ⟨(1+‖ψ 0‖)*A,by positivity,?_⟩
  intro M h L q r
  rw [←mul_sub,norm_mul]
  apply (mul_le_mul (le_add_of_nonneg_left zero_le_one) (v M h) (norm_nonneg _)
    (by positivity)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (signCostScale hn h q r) (by positivity)

theorem bulkContribution (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x)
    (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ L : ℝ, 0<L → L≤M^n →
      ‖weightedCount (sector x) f ψ M L - ψ 0 * signCount f M -
        (M:ℂ)^(n+2)/L * ((M:ℂ)^n * truncatedVolume (sector x) f (𝓕 ψ) M L (startTime l))‖ ≤
        C*countScale n M L := by
  obtain ⟨A,a,i⟩ := countReduction hn p g f ψ
  obtain ⟨B,b,j⟩ := centerEstimate (sector x) f (𝓕 ψ)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [i,scaleRange n (by norm_num : (0:ℝ)<1)] with l w v
  intro M lo hi L q r
  have m : 1≤M := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans lo
  have u : startTime l ≤ lowerCut M := by simpa using (v M lo hi).1
  have e := j M m L q _ (earlyTimes n l).1 u
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((M:ℂ)^(n+2)/L * center (sector x) f (𝓕 ψ) M L (startTime l)) _).trans
  apply (add_le_add (w M lo hi L q r) (le_refl _)).trans
  rw [←mul_sub,norm_mul,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0<M),abs_of_pos q]
  have z := e.trans (le_mul_of_one_le_right b.le (powerUnit hn m))
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left z (by positivity : 0≤M^(n+2)/L))).trans
  unfold countScale
  exact le_of_eq (by ring)

#print axioms signCostScale
#print axioms signContribution
#print axioms bulkContribution
end BoxCount
