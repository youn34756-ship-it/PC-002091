import ConeException

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def readPair (b : Bool) (x : Space (n+2)) := exchange b (x 0) (x (Fin.succ 0))

def readChart (b : Bool) (x : Space (n+2)) : Chart n :=
  ((diffCoord (readPair b x),sumCoord (readPair (!b) x),Fin.tail (Fin.tail x)),
    diffCoord (readPair (!b) x))

def readLast (b : Bool) (x : Space (n+2)) := sumCoord (readPair b x)

theorem placeRead (b : Bool) (x : Space (n+2)) :
    place b (readChart b x) (readLast b x) = x := by
  simp only [place,readChart,readLast,(rotateInverse _).2.2]
  have e := (congrArg (fun v : Space (n+1) => (Fin.cons (x 0) v : Space (n+2)))
    (Fin.cons_self_tail (Fin.tail x))).trans (Fin.cons_self_tail x)
  cases b <;> exact e

theorem readPlace (b : Bool) (z : Chart n) (v : ℝ) :
    readChart b (place b z v) = z := by
  cases b <;> simp [place,together,readChart,readPair,exchange,
    (rotateInverse _).1,(rotateInverse _).2.1]

theorem readHalf (b : Bool) (x : Space (n+2)) :
    x∈halfSpace b ↔ readChart b x∈wedge b := by
  have e := wedgeEquiv b (readChart b x) (readLast b x)
  rwa [placeRead] at e

theorem regularRead (b : Bool) {x : Space (n+2)} (h : x∈halfSpace b)
    (t : x∉exceptional n) : (readChart b x).1.1≠0 := by
  cases b <;> simp only [readChart,readPair,exchange,halfSpace,Set.mem_ofPred_eq,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,exceptional] at h t ⊢
  · intro u
    rw [u,abs_zero] at h
    exact t ⟨u,abs_nonpos_iff.mp h⟩
  intro u
  rw [u,abs_zero] at h
  exact (abs_nonneg _).not_gt h

theorem regularPlace (b : Bool) {z : Chart n} (e : z.1.1≠0) (v : ℝ) :
    place b z v ∉ exceptional n := by
  intro t
  have i : (readChart b (place b z v)).1.1=0 := by
    cases b
    · exact t.1
    · exact t.2
  rw [readPlace] at i
  exact e i

#print axioms placeRead
#print axioms readPlace
#print axioms readHalf
#print axioms regularRead
#print axioms regularPlace
end BoxCount
