import ConeRoot

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

theorem pairSize (x : Duo) : ‖x‖ ≤ 2*‖rotatePair x‖ := by
  let t := rotatePair x
  have a : |t.1| ≤ ‖t‖ := by rw [Prod.norm_def,Real.norm_eq_abs];exact le_max_left _ _
  have b : |t.2| ≤ ‖t‖ := by rw [Prod.norm_def,Real.norm_eq_abs];exact le_max_right _ _
  have j : diagCos≤1 := by nlinarith [diagSquare]
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  constructor
  · calc
      |x.1| = |diffCoord t| := congrArg _ (rotateInverse x).1.symm
      _ ≤ 2*‖t‖ := by
        rw [diffCoord,abs_mul,abs_of_pos diagPos]
        exact (mul_le_of_le_one_left (abs_nonneg _) j).trans
          ((abs_sub _ _).trans (by linarith))
  calc
    |x.2| = |sumCoord t| := congrArg _ (rotateInverse x).2.1.symm
    _ ≤ 2*‖t‖ := by
      rw [sumCoord,abs_mul,abs_of_pos diagPos]
      exact (mul_le_of_le_one_left (abs_nonneg _) j).trans
        ((abs_add_le _ _).trans (by linarith))

theorem togetherSize (b : Bool) (p q : Duo) (z : Space n) :
    ‖p‖≤‖together b p q z‖ ∧ ‖q‖≤‖together b p q z‖ ∧ ‖z‖≤‖together b p q z‖ := by
  have a := norm_le_pi_norm (together b p q z) 0
  have c := norm_le_pi_norm (together b p q z) (Fin.succ 0)
  have t : ‖z‖≤‖together b p q z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [together] using norm_le_pi_norm (together b p q z) i.succ.succ
  cases b
  · exact ⟨by simpa [together,exchange] using a,by simpa [together,exchange] using c,t⟩
  exact ⟨by simpa [together,exchange] using c,by simpa [together,exchange] using a,t⟩

theorem coreSize (b : Bool) (z : Chart n) (v : ℝ) :
    ‖z.1‖ ≤ 2*‖place b z v‖ := by
  obtain ⟨a,c,t⟩ := togetherSize b (rotatePair (z.1.1,v))
    (rotatePair (z.2,z.1.2.1)) z.1.2.2
  have i := pairSize (z.1.1,v)
  have j := pairSize (z.2,z.1.2.1)
  rw [Prod.norm_def,max_le_iff] at i j
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,place]
  exact ⟨by linarith [i.1],by linarith [j.2],by linarith [norm_nonneg z.1.2.2]⟩

theorem chartDecay (f : Weight (n+2)) :
    ∃ C : ℝ, 0<C ∧ ∀ b (z : Chart n) v, ‖f (place b z v)‖ ≤ C*envelope z.1 := by
  obtain ⟨A,a,t⟩ := weightDecay f (decayOrder (Core n))
  refine ⟨2^decayOrder (Core n)*A,by positivity,?_⟩
  intro b z v
  rw [envelope,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1+‖z.1‖≤2*(1+‖place b z v‖) by linarith [coreSize b z v])
    (decayOrder (Core n))) (norm_nonneg _)).trans
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (t _) (by positivity)

#print axioms pairSize
#print axioms togetherSize
#print axioms coreSize
#print axioms chartDecay
end BoxCount
