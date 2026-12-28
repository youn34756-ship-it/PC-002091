import NormalizedEscape

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def lowerCut (M : ℝ) := M^(-(21:ℝ)/20)
def longLimit (n : ℕ) (M : ℝ) := M^((n:ℝ)+1/20)
def escapePower (n : ℕ) (M : ℝ) := M^((n:ℝ)-1/5)

theorem upperRound (t : ℝ) (l : ℕ) :
    ((2:ℝ)^l)^t ≤ (2:ℝ)^⌈t*l⌉₊ := by
  rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_natCast _ (⌈t*l⌉₊),mul_comm (l:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem scaleRange (n : ℕ) {b : ℝ} (hb : 0<b) :
    ∀ᶠ l : ℕ in atTop, ∀ M : ℝ, 2^l≤M → M≤2*2^l →
      startTime l ≤ b*lowerCut M ∧ b*longLimit n M ≤ upperTime n l := by
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  filter_upwards [g.eventually (eventually_ge_atTop ((2:ℝ)^((21:ℝ)/20)/b)),
    g.eventually (eventually_ge_atTop (b*(2:ℝ)^((n:ℝ)+1/20)))] with l e f
  intro M lo hi
  let N := (2:ℝ)^l
  have p : 0<N := by unfold N;positivity
  have h := p.trans_le lo
  have u : (2:ℝ)^((21:ℝ)/20) ≤ N^((1:ℝ)/20)*b := (div_le_iff₀ hb).mp e
  have v : b*(2:ℝ)^((n:ℝ)+1/20) ≤ N^((1:ℝ)/20) := f
  constructor
  · have r := Real.rpow_le_rpow h.le hi (by norm_num : (0:ℝ)≤21/20)
    rw [Real.mul_rpow (by norm_num) p.le] at r
    rw [startTime,lowerCut,show -(21:ℝ)/20=-(21/20:ℝ) by ring,Real.rpow_neg h.le,
      ←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply r.trans
    apply le_trans (mul_le_mul_of_nonneg_right u (by positivity : 0≤N^((21:ℝ)/20)))
    rw [mul_comm _ b,mul_assoc,←Real.rpow_add p,show (1:ℝ)/20+21/20=11/10 by norm_num]
    exact mul_le_mul_of_nonneg_left (upperRound _ l) hb.le
  · have r := Real.rpow_le_rpow h.le hi (by positivity : (0:ℝ)≤n+1/20)
    rw [Real.mul_rpow (by norm_num) p.le] at r
    apply (mul_le_mul_of_nonneg_left r hb.le).trans
    rw [←mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right v (by positivity : 0≤N^((n:ℝ)+1/20)))
    rw [←Real.rpow_add p,show (1:ℝ)/20+(n+1/20)=(n:ℝ)+1/10 by ring]
    exact upperRound _ l

theorem scaleSaving {n l : ℕ} (hn : 2≤n) {M : ℝ} (lo : 2^l≤M) :
    threshold n l ≤ escapePower n M := by
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  rw [threshold,scoreLevel,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),escapePower]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    (by linarith : (n:ℝ)-1/4 ≤ n-1/5)).trans (Real.rpow_le_rpow (by positivity) lo
      (by linarith))

#print axioms upperRound
#print axioms scaleRange
#print axioms scaleSaving
end BoxCount
