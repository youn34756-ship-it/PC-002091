import DoubleChart

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def halfSpace (b : Bool) : Set (Space (n+2)) :=
  {x | if b then |diffCoord (x 0)| < |diffCoord (x (Fin.succ 0))|
       else |diffCoord (x (Fin.succ 0))| ≤ |diffCoord (x 0)|}

def wedge (b : Bool) : Set (Chart n) :=
  {z | if b then |z.2| < |z.1.1| else |z.2| ≤ |z.1.1|}

theorem halfMeas (b : Bool) : MeasurableSet (halfSpace (n:=n) b) := by
  cases b
  · apply measurableSet_le <;> unfold diffCoord <;> fun_prop
  apply measurableSet_lt <;> unfold diffCoord <;> fun_prop

theorem wedgeMeas (b : Bool) : MeasurableSet (wedge (n:=n) b) := by
  cases b
  · apply measurableSet_le <;> fun_prop
  apply measurableSet_lt <;> fun_prop

theorem wedgeEquiv (b : Bool) (z : Chart n) (v : ℝ) :
    place b z v ∈ halfSpace b ↔ z∈wedge b := by
  cases b <;> simp [halfSpace,place,together,exchange,wedge,(rotateInverse _).1]

theorem halfSum {g : Space (n+2) → ℂ} (h : Integrable g) :
    (∫ x, g x) = (∫ x in halfSpace false, g x)+(∫ x in halfSpace true, g x) := by
  rw [←setIntegral_union _ (halfMeas _) h.integrableOn h.integrableOn]
  · rw [show halfSpace (n:=n) false ∪ halfSpace true=Set.univ by
      ext x;simp [halfSpace,le_or_gt],setIntegral_univ]
  exact Set.disjoint_left.mpr fun x a t => by
    simp only [halfSpace,Set.mem_ofPred_eq,Bool.false_eq_true,ite_false,ite_true] at a t
    exact not_lt_of_ge a t

#print axioms halfMeas
#print axioms wedgeMeas
#print axioms wedgeEquiv
#print axioms halfSum
end BoxCount
