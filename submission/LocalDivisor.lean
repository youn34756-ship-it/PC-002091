import Frequencies
import IntegerImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem cutoff {e : ℝ} (he : 0<e) : ∃ P : ℕ, ∀ p : ℕ, P≤p → 2≤(p:ℝ)^e := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((2:ℝ)^(1/e))
  refine ⟨P,fun p hp => ?_⟩
  have b : (2:ℝ)^(1/e) ≤ p := hP.le.trans (by exact_mod_cast hp)
  have t := Real.rpow_le_rpow (by positivity) b he.le
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div,inv_mul_cancel₀ he.ne',Real.rpow_one] at t
  exact t

theorem localLarge {p : ℕ} {e : ℝ} (h : 2≤(p:ℝ)^e) (a : ℕ) :
    (a:ℝ)+1 ≤ ((p:ℝ)^e)^a := by
  apply le_trans _ (pow_le_pow_left₀ (by norm_num) h a)
  exact_mod_cast (show a+1≤2^a from Nat.lt_two_pow_self)

theorem localSmall {p : ℕ} {e : ℝ} (he : 0<e) (hp : 2≤p) (a : ℕ) :
    (a:ℝ)+1 ≤ (1+1/((2:ℝ)^e-1))*((p:ℝ)^e)^a := by
  have b : 0<(2:ℝ)^e-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
  have z : (2:ℝ)^e ≤ (p:ℝ)^e := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) he.le
  have m := one_add_mul_le_pow (show -2≤(2:ℝ)^e-1 by linarith) a
  rw [add_sub_cancel] at m
  have w := m.trans (pow_le_pow_left₀ (by positivity) z _)
  have y : (a:ℝ) ≤ 1/((2:ℝ)^e-1)*((p:ℝ)^e)^a := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ b]
    linarith
  have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) b.le
  linarith

theorem divisorFactorization (n : ℕ) (hn : n≠0) (e : ℝ) :
    ∏ p ∈ n.primeFactors, ((p:ℝ)^e)^(n.factorization p) = (n:ℝ)^e := by
  have f : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)=(n:ℝ) := by
    have b := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod,Nat.support_factorization] at b
    exact_mod_cast b
  conv => rhs;rw [←f]
  generalize n.primeFactors = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    rw [prod_insert h,prod_insert h,Real.mul_rpow (by positivity) (by positivity),ih,
      ←Real.rpow_natCast_mul (by positivity),mul_comm (↑(n.factorization p):ℝ),
      Real.rpow_mul_natCast (by positivity)]

#print axioms cutoff
#print axioms localLarge
#print axioms localSmall
#print axioms divisorFactorization
end BoxCount
