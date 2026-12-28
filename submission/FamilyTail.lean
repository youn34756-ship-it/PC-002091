import TestCodes

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A V N : ℝ}

def badSet (n : ℕ) (N a h : ℝ) (m : ℕ) :=
  ⋃ w : ProductCode n N, excessive (decodeFactors w) (readLetter w.2) a h m (scoreLevel n N)

theorem familyTail (hn : 2≤n) (hA : 0<A) (hV : 0<V) :
    ∃ D : ℝ, 0<D ∧ ∀ N : ℝ, 1≤N → ∀ a h : ℝ, 0<a → a≤1 → 0≤h → ∀ m : ℕ,
      1/a≤2*N^((11:ℝ)/10) → 2^m*h≤2*N^((n:ℝ)+1/10) →
      (m:ℝ)+1≤V*N^((1:ℝ)/4) →
      (ratioLaw A (n+1)).real (badSet n N a h m) ≤ D*N^(-(1:ℝ)/2) := by
  obtain ⟨C,c,t⟩ := tailEstimate hn hA
  let H := 2*Real.sqrt (C*2^n)+8*V^2*C
  have p : 0<H := by unfold H;positivity
  refine ⟨20^(n+2)*H,by positivity,?_⟩
  intro N hN a h ha ha' hh m i j s
  have q : 0<N := by linarith
  let S := fun w : ProductCode n N =>
    excessive (decodeFactors w) (readLetter w.2) a h m (scoreLevel n N)
  have d (w : ProductCode n N) :
      (ratioLaw A (n+1)).real (S w) ≤ H*N^(-(3:ℝ)/5) := by
    apply (t N hN _ _ (codeValid w) a h (scoreLevel n N) ha ha' hh
      (by unfold scoreLevel;positivity) m).trans
    unfold H
    rw [add_mul]
    exact add_le_add (earlyPower hn hN c ha i) (latePower hn hN c hV hh j s)
  have e := measureReal_biUnion_finset_le (μ:=ratioLaw A (n+1)) univ S
  simp only [mem_univ,Set.iUnion_true] at e
  apply e.trans
  apply le_trans (sum_le_sum (s:=univ) (fun w _ => d w))
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (codeCard n hN) (by positivity :
    0≤H*N^(-(3:ℝ)/5))).trans
  rw [mul_mul_mul_comm,←Real.rpow_add q]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
    (by positivity)

#print axioms familyTail
end BoxCount
