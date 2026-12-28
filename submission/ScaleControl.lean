import EarlyRange

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def smallExponent (d : ℕ) := 1/(1000*(d:ℝ))

theorem costPower {d : ℕ} (hd : 0<d) {N C : ℝ} (hN : 1≤N) (hC : 1≤C) :
    (C*(N^smallExponent d)^3*(1+Real.log N))^d ≤
    (C*(1+1/smallExponent d))^d * N^((1:ℝ)/250) := by
  let δ := smallExponent d
  have w : 0<(d:ℝ) := by exact_mod_cast hd
  have h : 0<δ := by unfold δ smallExponent;positivity
  have p : 0<N := by linarith
  have t := Real.one_le_rpow hN h.le
  have u := Real.log_le_sub_one_of_pos (by positivity : 0<N^δ)
  rw [Real.log_rpow p] at u
  have l : 1+Real.log N ≤ (1+1/δ)*N^δ := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add t ((le_div_iff₀ h).mpr (by linarith))
  have e : δ*4*(d:ℝ) = (1:ℝ)/250 := by unfold δ smallExponent;field_simp;ring
  have c : 0<C := by linarith
  have r := Real.log_nonneg hN
  apply le_trans (pow_le_pow_left₀ _ (mul_le_mul_of_nonneg_left l
    (by positivity : 0≤C*(N^δ)^3)) d)
  · rw [←e,Real.rpow_mul_natCast p.le,show δ*4=δ*(↑(4:ℕ) : ℝ) by norm_num,
      Real.rpow_mul_natCast p.le,←mul_pow]
    exact le_of_eq (by congr 1;ring)
  · positivity

theorem commonControl {d : ℕ} (hd : 0<d) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∃ B : ℝ, 0≤B ∧
      B^d ≤ C*N^((1:ℝ)/250) ∧ ∀ f, testFunction N (smallExponent d) f → Controlled B f := by
  have w : 1≤(d:ℝ) := by exact_mod_cast hd
  have p : 0<smallExponent d := by unfold smallExponent;positivity
  have u : smallExponent d≤1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨C,h,r⟩ := testControl p u
  have c : 0<C := by linarith
  refine ⟨(C*(1+1/smallExponent d))^d,by positivity,?_⟩
  intro N hn
  have q := Real.log_nonneg hn
  exact ⟨_,by positivity,costPower hd hn h,r N hn⟩

#print axioms costPower
#print axioms commonControl
end BoxCount
