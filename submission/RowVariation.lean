import Shortest

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem rowPerturb {N : ℝ} (hn : 0<N) (s t : ℝ) (q : ℕ) (p : ℤ) :
    rowLen N t q p ≤ rowLen N s q p+N*q*|s-t| := by
  let d := N*q*|s-t|
  let u := N*((q:ℝ)*s-p)
  let w := N*((q:ℝ)*t-p)
  let l := rowLen N s q p
  have pos : 0≤d := by dsimp [d];positivity
  have z : |u|≤l := by
    simpa [u,l] using (rowLen_lower hn s (q:ℤ) p).2
  have v : |w|≤|u|+d := by
    have b : w=u+N*q*(t-s) := by unfold w u;ring
    rw [b]
    apply (abs_add_le _ _).trans
    rw [abs_mul (N*q),abs_of_nonneg (show 0≤N*q by positivity),abs_sub_comm t]
  have a : l^2=((q:ℝ)/N)^2+u^2 := by simp only [l,rowLen_sq,Int.cast_natCast,u]
  have k := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at k
  have y : ((q:ℝ)/N)^2+w^2 ≤ (l+d)^2 := by
    nlinarith only [a,k,sq_abs u,mul_le_mul_of_nonneg_right z pos]
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg ((abs_nonneg _).trans z) pos,by simpa only [Int.cast_natCast] using y⟩

theorem invPerturb {N : ℝ} (hn : 0<N) (s t : ℝ) (q : ℕ) (p : ℤ) (nz : q≠0 ∨ p≠0) :
    rowInv N s q p-rowInv N t q p ≤ N^3*|s-t| := by
  by_cases b : q=0
  · subst q;simp [rowInv,rowLen_base hn];positivity
  have pos : (q:ℤ)≠0 ∨ p≠0 := by omega
  have u := rowLen_pos hn s pos
  have v := rowLen_pos hn t pos
  have f := (rowLen_lower hn s q p).1
  have g := (rowLen_lower hn t q p).1
  rw [Int.cast_natCast,abs_of_nonneg (by positivity),div_le_iff₀ hn] at f g
  have l : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have y : (q:ℝ) ≤ (rowLen N s q p*N)*(rowLen N t q p*N) :=
    f.trans (le_mul_of_one_le_right (by positivity) (l.trans g))
  rw [rowInv,rowInv,←one_div,←one_div,div_sub_div _ _ u.ne' v.ne',div_le_iff₀ (by positivity)]
  have z := mul_le_mul_of_nonneg_left y (show 0≤N*|s-t| by positivity)
  linarith only [rowPerturb hn s t q p,z]

theorem maxVariation {N : ℝ} (hn : 0<N) (s t : ℝ) :
    |latticeMax N s-latticeMax N t| ≤ N^3*|s-t| := by
  have f (x y : ℝ) : latticeMax N x-latticeMax N y ≤ N^3*|x-y| := by
    obtain ⟨q,p,nz,e⟩ := realizes hn x
    rw [e]
    exact (sub_le_sub_left (latticeUpper hn y (show (q:ℤ)≠0 ∨ p≠0 by omega)) _).trans
      (invPerturb hn x y q p nz)
  exact abs_le.mpr ⟨by have := f t s;rw [abs_sub_comm t s] at this;linarith,f s t⟩

theorem maxPeriod {N : ℝ} (hn : 0<N) : Function.Periodic (latticeMax N) 1 := by
  intro x
  have b (q p : ℤ) : rowInv N (x+1) q (p+q)=rowInv N x q p := by
    unfold rowInv rowLen;push_cast;congr 2;ring
  apply le_antisymm
  · obtain ⟨q,p,h,e⟩ := realizes hn (x+1)
    rw [e,←sub_add_cancel p (q:ℤ),b]
    exact latticeUpper hn _ (by omega)
  · obtain ⟨q,p,h,e⟩ := realizes hn x
    rw [e,←b]
    exact latticeUpper hn _ (by omega)

#print axioms rowPerturb
#print axioms invPerturb
#print axioms maxVariation
#print axioms maxPeriod
end BoxCount
