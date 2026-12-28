import EscapeIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)} {b N M β : ℝ}


def escapeClaim (x : Ratios (n+1)) (b : ℝ) : Prop :=
  1<betaAt n ∧ ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℝ in atTop, ∀ L : ℝ, 1≤L →
    L≤M^((n:ℝ)+1/20) →
    (1/L)*escapeIntegral x b M L ≤ C*(1+M^((n:ℝ)-1/5)/L)

theorem escapeFromTests (hn : 2≤n) (hx : ∀ i, 0<x i) (hb : 0<b)
    (d : testLimits (ratios x b)) : escapeClaim x b := by
  obtain ⟨C,c,v⟩ := normalizedEscape d
  let K := 2*(flowCost x b ^ betaAt n)*(1/b)
  have k : 0<K := by have := flowCostPositive hx hb;unfold K;positivity
  refine ⟨(betaInterval n).1,K*(5+C*b),by positivity,?_⟩
  obtain ⟨m,w⟩ := eventually_atTop.1 (v.and (scaleRange n hb))
  filter_upwards [eventually_ge_atTop ((2:ℝ)^m)] with M hM
  have h : 1≤M := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hM
  obtain ⟨l,lo,hi⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  have j : m≤l := by
    have e := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).lt_iff_lt.mp
      (lt_of_le_of_lt hM hi)
    omega
  rw [pow_succ'] at hi
  obtain ⟨e,t⟩ := w l j
  obtain ⟨a,u⟩ := t M lo hi.le
  intro L p r
  have z : lowerCut M≤L := (Real.rpow_le_one_of_one_le_of_nonpos h
    (by norm_num : -(21:ℝ)/20≤0)).trans p
  have s := e _ _ a (mul_le_mul_of_nonneg_left z hb.le)
    ((mul_le_mul_of_nonneg_left r hb.le).trans u)
  have y := (escapeCompare hx hb (one_le_pow₀ (by norm_num)) lo hi.le z).trans
    (mul_le_mul_of_nonneg_left s k.le)
  have hL : 0<L := by linarith
  have hP : 0<escapePower n M := Real.rpow_pos_of_pos (by linarith : 0<M) _
  rw [one_div,inv_mul_eq_div,div_le_iff₀ hL]
  apply y.trans
  have q := scaleSaving hn lo
  change K*(5*threshold n l+C*(b*L))≤K*(5+C*b)*(1+escapePower n M/L)*L
  rw [mul_assoc K, mul_assoc K,mul_assoc (5+C*b),add_mul 1,one_mul,div_mul_cancel₀ _ hL.ne']
  apply mul_le_mul_of_nonneg_left _ k.le
  linarith only [mul_pos (mul_pos c hb) hP,q,hL]

theorem escapeByRanks (hn : 2≤n) (hx : ∀ i, 0<x i) (hb : 0<b)
    (r : rankAvoidance (ratios x b)) : escapeClaim x b :=
  escapeFromTests hn hx hb (rankEndpoints hn (fun i => div_nonneg (hx i).le hb.le) r)

theorem escapeForRatios (hn : 2≤n) :
    ∀ᵐ y : Ratios (n+1), (∀ i, 0<y i) → ∀ b : ℝ, 0<b →
      escapeClaim (fun i => y i*b) b := by
  filter_upwards [ranksAlmostEverywhere n] with y a
  intro p b hb
  apply escapeByRanks hn (fun i => mul_pos (p i) hb) hb
  have e : ratios (fun i => y i*b) b = y := by
    funext i;rw [ratios,mul_div_cancel_right₀ _ hb.ne']
  rw [e];exact a

#print axioms escapeFromTests
#print axioms escapeByRanks
#print axioms escapeForRatios
end BoxCount
