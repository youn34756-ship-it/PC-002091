import LatticeRows

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem negRow (N s : ℝ) (q p : ℤ) : rowInv N s (-q) (-p)=rowInv N s q p := by
  unfold rowInv rowLen
  push_cast;congr 2;ring

theorem posRowBound {N : ℝ} (h : 0<N) (s : ℝ) {q : ℤ} (hq : 0<q) (p : ℤ) :
    rowInv N s q p ≤ latticeMax N s := by
  have u : (0:ℝ)<q := by exact_mod_cast hq
  by_cases b : (q:ℝ)≤N^2
  · have e : (q.toNat:ℤ)=q := by omega
    have e' : (q.toNat:ℝ)=q := by exact_mod_cast e
    have m : q.toNat ∈ choices N :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (e'.trans_le b)))
    have c := le_sup' (candidate N s) m
    rw [candidate,ite_eq_right (show q.toNat≠0 by omega),e,e'] at c
    exact (shortRow h s hq.ne' p).trans c
  · have d : N≤rowLen N s q p := by
      apply le_trans _ (rowLen_lower h s q p).1
      rw [abs_of_pos u,le_div_iff₀ h];nlinarith
    apply le_trans _ (baseHeight N s)
    rw [rowInv,←one_div];exact one_div_le_one_div_of_le h d

theorem latticeUpper {N : ℝ} (h : 0<N) (s : ℝ) {q p : ℤ} (nz : q≠0 ∨ p≠0) :
    rowInv N s q p ≤ latticeMax N s := by
  rcases lt_trichotomy q 0 with t|t|t
  · rw [←negRow];exact posRowBound h s (by omega) _
  · have z : (1:ℝ)≤|(p:ℝ)| := by
      have a : (1:ℤ)≤|p| := by rw [←Int.natCast_natAbs];omega
      simpa only [Int.cast_one,Int.cast_abs] using (Int.cast_le (R:=ℝ)).mpr a
    apply le_trans _ (baseHeight N s)
    rw [rowInv,t,rowLen_base h,←one_div]
    exact one_div_le_one_div_of_le h (le_mul_of_one_le_right h.le z)
  · exact posRowBound h s t p

theorem realizes {N : ℝ} (h : 0<N) (s : ℝ) :
    ∃ (q : ℕ) (p : ℤ), (q≠0 ∨ p≠0) ∧ latticeMax N s=rowInv N s q p := by
  obtain ⟨q,_,e⟩ := maxChosen N s
  unfold candidate at e
  split at e
  · exact ⟨0,1,.inr (by decide),by simp [e,rowInv,rowLen_base h]⟩
  · next hq => exact ⟨q,round (q*s),.inl hq,by simpa using e⟩

theorem shortestRow {N : ℝ} (h : 0<N) (s : ℝ) :
    ∃ q p : ℤ, (q≠0 ∨ p≠0) ∧ latticeMax N s=(rowLen N s q p)⁻¹ ∧
     ∀ r u : ℤ, r≠0 ∨ u≠0 → rowLen N s q p ≤ rowLen N s r u := by
  obtain ⟨q,p,w,t⟩ := realizes h s
  have nz : (q:ℤ)≠0 ∨ p≠0 := by omega
  refine ⟨q,p,nz,t,?_⟩
  intro r u ne
  have z := latticeUpper h s ne
  rw [t,rowInv,rowInv,←one_div,←one_div] at z
  exact (one_div_le_one_div (rowLen_pos h s ne) (rowLen_pos h s nz)).mp z

theorem unitBounds {N : ℝ} (h : 1≤N) (s : ℝ) :
    0<latticeMax N s ∧ latticeMax N s ≤ N := by
  have hn : 0<N := by linarith
  refine ⟨lt_of_lt_of_le (by positivity) (baseHeight _ _),?_⟩
  obtain ⟨q,p,w,e⟩ := realizes hn s
  rw [e,rowInv,←one_div,div_le_iff₀ (rowLen_pos hn s (by omega))]
  by_cases b : q=0
  · have a : (1:ℝ)≤|(p:ℝ)| := by
      simpa only [Int.cast_one,Int.cast_abs] using
        (Int.cast_le (R:=ℝ)).mpr (show (1:ℤ)≤|p| by rw [←Int.natCast_natAbs];omega)
    rw [b,Nat.cast_zero,rowLen_base hn]
    exact one_le_mul_of_one_le_of_one_le h (one_le_mul_of_one_le_of_one_le h a)
  · have z := (rowLen_lower hn s (q:ℤ) p).1
    rw [Int.cast_natCast,abs_of_nonneg (by positivity),div_le_iff₀ hn] at z
    have : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
    linarith

#print axioms negRow
#print axioms posRowBound
#print axioms latticeUpper
#print axioms realizes
#print axioms shortestRow
#print axioms unitBounds
end BoxCount
