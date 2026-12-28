import GridScales

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def badAt (n l : ℕ) :=
  badSet n (2^l) (startTime l) (timeStep n l) (depthAt n l)

theorem dyadicTail {n : ℕ} {A : ℝ} (hn : 2≤n) (hA : 0<A) :
    ∃ D : ℝ, 0<D ∧ ∀ l : ℕ,
      (ratioLaw A (n+1)).real (badAt n l) * 2^(l/2) ≤ D := by
  obtain ⟨V,v,q⟩ := depthBound n
  obtain ⟨D,d,r⟩ := familyTail hn hA v
  refine ⟨D,d,?_⟩
  intro l
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have t : 0<startTime l := by unfold startTime;positivity
  have u : startTime l≤1 := by
    unfold startTime
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by norm_num))
      |>.trans (by norm_num)
  have e : 1/startTime l≤2*((2:ℝ)^l)^((11:ℝ)/10) := by
    rw [startTime,one_div_one_div]
    exact roundPower (by norm_num) _
  have j : 2^depthAt n l*timeStep n l ≤ 2*((2:ℝ)^l)^((n:ℝ)+1/10) := by
    rw [stepSize]
    exact roundPower (by positivity) _
  have p : (2:ℝ)^(l/2) ≤ ((2:ℝ)^l)^((1:ℝ)/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have f : ((l/2:ℕ):ℝ)*2≤l := by exact_mod_cast Nat.div_mul_le_self l 2
    linarith
  apply le_trans (mul_le_mul (r _ h _ _ t u (by unfold timeStep;positivity) _ e j (q l))
    p (by positivity) (by positivity))
  rw [mul_assoc,←Real.rpow_add (by positivity)]
  norm_num

#print axioms dyadicTail
end BoxCount
