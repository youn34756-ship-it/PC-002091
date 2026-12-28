import ModeIntegrals

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n l : ℕ} {x : Ratios (n+1)}

def modeTerm (f : Weight (n+2)) (l : ℕ) (M : ℝ) (rev : Bool) (x : Ratios (n+1))
    (T : ℝ) (v : Site (n+2)) :=
  boxCoeff (testRadius n l) (sample f M) v * modeInt n l rev x T v

def passband (n l : ℕ) := sites (n+2) (lowRadius n l)
def allModes (n l : ℕ) := sites (n+2) (testRadius n l)

theorem lowSum (hn : 2≤n) (d : testLimits x) (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ M : ℝ, ∀ rev : Bool, ∀ T : ℝ,
      startTime l≤T → T≤upperTime n l →
      ‖∑ v ∈ allModes n l with v∈passband n l, modeTerm f l M rev x T v‖ ≤
        C*escapePower n (2^l) := by
  obtain ⟨C,c,t⟩ := schwartzDecay f 0
  refine ⟨9^(n+2)*C*6,by positivity,?_⟩
  filter_upwards [lowPrimitive hn d] with l j
  intro M rev T a b
  let S := (allModes n l).filter fun v => v∈passband n l
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have e : (S.card:ℝ)≤9^(n+2)*((2:ℝ)^l)^((3:ℝ)/500) := by
    apply le_trans _ (lowCount n h)
    exact Nat.cast_le.mpr (card_le_card (show S⊆passband n l from fun _ q => (mem_filter.mp q).2))
  have p : ∀ v, ‖boxCoeff (testRadius n l) (sample f M) v‖≤C := by
    intro v
    apply boxCoeffBound
    intro z _
    simpa [sample] using t (atScale M z)
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=(S.card:ℝ)*(C*(6*threshold n l)))
  · rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro v hv
    rw [modeTerm,norm_mul]
    exact mul_le_mul (p v) (j rev v (mem_filter.mp hv).2 T a b) (norm_nonneg _) c.le
  rw [threshold,scoreLevel,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  apply (mul_le_mul_of_nonneg_right e (by positivity)).trans
  have u := Real.rpow_le_rpow_of_exponent_le h (show (3:ℝ)/500+(n-1/4)≤(n:ℝ)-1/5 by linarith)
  rw [Real.rpow_add (by positivity)] at u
  unfold escapePower
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0≤9^(n+2)*C*6)]

theorem highSum (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℕ, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      ∀ rev : Bool, ∀ T : ℝ, startTime l≤T → T≤upperTime n l →
      ‖∑ v ∈ allModes n l with v∉passband n l, modeTerm f l M rev x T v‖ ≤ C := by
  let K := 2*(2*(n+2))
  let J := K+K+(n+1)
  let B := (5:ℝ)^(2*(n+2))
  obtain ⟨C,c,t⟩ := highDecay n f J
  refine ⟨B*(C*(B*2*3)),by unfold B;positivity,?_⟩
  intro l M lo hi rev T a b
  let N := (2:ℝ)^l
  have h : 1≤N := one_le_pow₀ (by norm_num)
  have p : 0<N := by linarith
  have q : 0<B := by unfold B;positivity
  let S := (allModes n l).filter fun v => v∉passband n l
  have e : ((allModes n l).card:ℝ)≤B*N^K := wholeCount n (n+2) h
  have w : (S.card:ℝ)≤B*N^K := le_trans (by exact_mod_cast card_filter_le _ _) e
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=(S.card:ℝ)*(C/N^J*(B*N^K*2*(3*N^(n+1)))))
  · rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro v hv
    obtain ⟨y,z⟩ := mem_filter.mp hv
    rw [modeTerm,norm_mul]
    apply mul_le_mul ((le_div_iff₀ (by positivity)).mpr (t N h M lo hi v y z)) _
      (norm_nonneg _) (by positivity)
    apply (crudeMode rev x a b v).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by norm_num)) (by positivity)
  apply (mul_le_mul_of_nonneg_right w (by positivity)).trans
  unfold J
  rw [pow_add N (K+K),pow_add N K K]
  exact le_of_eq (by field_simp)

#print axioms lowSum
#print axioms highSum
end BoxCount
