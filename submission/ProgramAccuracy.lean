import EntryAccuracy

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n A : ℕ} {f : LetterRoutine}

theorem supApprox {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (y : ι → ℚ) (e : ∀ i, |x i-y i|≤1) :
    |univ.sup' univ_nonempty x-((univ.sup' univ_nonempty y:ℚ):ℝ)|≤1 := by
  obtain ⟨i,hi,r⟩ := exists_mem_eq_sup' univ_nonempty x
  obtain ⟨j,hj,s⟩ := exists_mem_eq_sup' univ_nonempty y
  have u : (y i:ℝ)≤((univ.sup' univ_nonempty y:ℚ):ℝ) := by exact_mod_cast le_sup' y hi
  have v := le_sup' x hj
  rw [abs_le]
  constructor
  · rw [s]
    linarith [(abs_le.mp (e j)).1]
  · rw [r]
    linarith [(abs_le.mp (e i)).2]

theorem programAccuracy (a : 1≤A) (u : ∀ᶠ l in atTop, letterPrecision f n l) :
    accurate A (evaluateQ f n) := by
  filter_upwards [budgetEventually n (show 1≤(A:ℝ) by exact_mod_cast a),u] with l b d
  dsimp only
  intro p hp
  rw [evaluationEq]
  exact supApprox (fun i => scoreValue i (gridPoint (meshBlock (n+1)*l) p)) _
    (entryAccuracy d a b hp)

#print axioms supApprox
#print axioms programAccuracy
end BoxCount
