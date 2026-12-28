import ChartRecovery

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

def patch (n : ℕ) (b : Bool) : Set (Chart n) := wedge b ∩ {z | z.1.1≠0}

def facePiece (y : Ratios (n+2)) (b : Bool) :=
  {x | (boxQ y).value x=0 ∧ x∈halfSpace b ∧ x∉exceptional n}

theorem patchMeas (n : ℕ) (b : Bool) : MeasurableSet (patch n b) :=
  (wedgeMeas b).inter ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0).compl)

theorem chartBijection (p : ∀ i, 0<y i) (b : Bool) :
    Set.BijOn (sheet y b) (patch n b) (facePiece y b) := by
  refine ⟨fun z h => ⟨sheetCone p b h.2,(wedgeEquiv b z _).mpr h.1,regularPlace b h.2 _⟩,
    fun z _ t _ e => ?_,?_⟩
  · have j := congrArg (readChart b) e
    simpa only [sheet,readPlace] using j
  rintro x ⟨t,g,h⟩
  have j := regularRead b g h
  refine ⟨readChart b x,⟨(readHalf b x).mp g,j⟩,?_⟩
  have w := rootFormula p b j (readLast b x)
  rw [placeRead,t,eq_comm,mul_eq_zero] at w
  rw [sheet,←sub_eq_zero.mp (w.resolve_left (slopeNonzero p b j)),placeRead]

theorem coneCover (y : Ratios (n+2)) :
    Disjoint (facePiece y false) (facePiece y true) ∧
    facePiece y false ∪ facePiece y true =
      {x | (boxQ y).value x = 0} \ exceptional n := by
  constructor
  · apply Set.disjoint_left.mpr
    intro x h t
    exact not_lt_of_ge (show |diffCoord (x (Fin.succ 0))| ≤ |diffCoord (x 0)| from h.2.1) t.2.1
  ext x
  simp only [facePiece,Set.mem_union,Set.mem_sdiff,Set.mem_ofPred_eq,halfSpace,
    Bool.false_eq_true,ite_false,ite_true]
  rcases le_or_gt |diffCoord (x (Fin.succ 0))| |diffCoord (x 0)| with h|h
  · simp only [h,and_false,true_and,false_and,or_false,not_lt_of_ge h]
  simp only [h,and_false,true_and,false_and,false_or,not_le_of_gt h]

#print axioms patchMeas
#print axioms chartBijection
#print axioms coneCover
end BoxCount
