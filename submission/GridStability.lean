import ScoreMax

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n l : ℕ}

theorem gridStability (n : ℕ) :
    ∀ᶠ l in atTop, ∀ x y : Ratios (n+1), (∀ i, |x i-y i|≤timeStep n l) →
      |gridScore n l x-gridScore n l y|≤1 := by
  have p : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  have u : smallExponent (n+2)≤1/4 := by
    unfold smallExponent
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨C,k⟩ := uniformProfile p u
  filter_upwards [meshError n] with l bound
  have h := k (2^l) (one_le_pow₀ (by norm_num))
  have r : 0≤timeStep n l := by unfold timeStep;positivity
  have e (x y : Ratios (n+1)) (d : ∀ i, |x i-y i|≤timeStep n l) :
      gridScore n l x-gridScore n l y≤1 := by
    obtain ⟨⟨w,j⟩,s⟩ := scoreEq n l x
    have v := codeValid w
    apply le_trans (sub_le_sub s.le (scoreLe (n:=n) (l:=l) (w,j) y))
    apply (le_abs_self _).trans
    apply le_trans _ bound
    have q (a b : ℝ) := bothVariations (x:=x) (y:=y) (a:=a) (b:=b) (F:=decodeFactors w) (fun i => h _ (v.1 i)) (h _ v.2)
      (U:=rangeBound n l) r
    cases j with
    | none =>
      obtain ⟨a,b,c⟩ := earlyTimes n l
      exact (q _ _ a b c d).1
    | some j =>
      obtain ⟨a,b⟩ := stepTimes n l j.val (Nat.le_of_lt_succ j.isLt)
      exact (q _ _ (by norm_num) a b d).2
  intro x y d
  rw [abs_sub_le_iff]
  exact ⟨e x y d,e y x (fun i => by rw [abs_sub_comm];exact d i)⟩

theorem insideCell {p : Fin (n+1) → ℤ} {x : Ratios (n+1)}
    (h : x ∈ gridCell (meshBlock (n+1)*l) p) :
    ∀ i, |x i-gridPoint (meshBlock (n+1)*l) p i|≤timeStep n l := by
  intro i
  have r := h i trivial
  unfold gridPoint timeStep
  rw [abs_of_pos (sub_pos.mpr r.1)]
  have e := r.2
  rw [add_div] at e
  linarith

theorem cornerEstimate (l : ℕ) (x : Ratios (n+1)) :
    ∀ i, |x i-gridPoint (meshBlock (n+1)*l) (corner (meshBlock (n+1)*l) x) i|≤timeStep n l := by
  intro i
  have e := cornerClose (meshBlock (n+1)*l) x i
  simp only [atCorner,Nat.cast_pow,Nat.cast_ofNat] at e
  exact e.le

#print axioms gridStability
#print axioms insideCell
#print axioms cornerEstimate
end BoxCount
