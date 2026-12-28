import TruncatedExpansion

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n d l : ℕ} {x : Ratios (n+1)} {M N T L : ℝ}

open scoped FourierTransform


theorem windowFloor (lo : (2:ℝ)^l≤M) :
    M^((9:ℝ)/10)/2 ≤ M^2*startTime l := by
  have p : 0<M := lt_of_lt_of_le (by positivity) lo
  have u := (roundPower (show (0:ℝ)≤11/10 by norm_num) l).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) lo (by norm_num)) (by norm_num))
  rw [startTime,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left u (by positivity)).trans
  rw [div_mul_eq_mul_div,mul_left_comm, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),
    ←Real.rpow_add p,show (9:ℝ)/10+11/10=2 by norm_num, Real.rpow_two]

theorem physicalCount (hn : 2≤n) (p : ∀ i, 0<x i) {b : ℝ} (q : 0<b)
    (g : arithmeticCondition (ratios x b)) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℝ in atTop, ∃ a : ℝ, 0<a ∧
      M^((9:ℝ)/10)/2≤M^2*a ∧ a≤lowerCut M ∧
      ∀ L : ℝ, 1≤L → L≤M^n →
      ‖weightedCount (Fin.cons b x) f ψ M L -
        truncateAt n (sector (ratios x b)) f (normalize q ψ) M L a‖ ≤ C*countScale n M L := by
  obtain ⟨C,c,v⟩ := truncatedExpansion hn (fun i => div_pos (p i) q) g f (normalize q ψ)
  refine ⟨C,c,?_⟩
  obtain ⟨m,w⟩ := eventually_atTop.1 (v.and (scaleRange n (by norm_num : (0:ℝ)<1)))
  filter_upwards [eventually_ge_atTop ((2:ℝ)^m)] with M hM
  have h : 1≤M := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hM
  obtain ⟨l,lo,hi⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
  have j : m≤l := by
    have e := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).lt_iff_lt.mp
      (lt_of_le_of_lt hM hi)
    omega
  rw [pow_succ'] at hi
  obtain ⟨e,t⟩ := w l j
  refine ⟨startTime l,by unfold startTime;positivity,windowFloor lo,?_,?_⟩
  · simpa using (t M lo hi.le).1
  intro L r u
  rw [physicalIdentity q]
  exact e M lo hi.le L (by linarith) u

#print axioms windowFloor
#print axioms physicalCount
end BoxCount
