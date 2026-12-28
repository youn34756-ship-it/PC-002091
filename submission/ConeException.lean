import ConeIntegral
import SurfaceImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def exceptional (n : ℕ) : Set (Space (n+2)) :=
  {x | diffCoord (x 0)=0 ∧ diffCoord (x (Fin.succ 0))=0}

def doubleDiagonal (n : ℕ) : Core n →L[ℝ] Space (n+2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => together false (z.1,z.1) (z.2.1,z.2.1) z.2.2
      map_add' := by
        intro z w;funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl
      map_smul' := by
        intro a z;funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl }

theorem diagonalCoord {z : Duo} (e : diffCoord z=0) : (z.1,z.1)=z := by
  rw [diffCoord,mul_eq_zero] at e
  exact Prod.ext rfl (sub_eq_zero.mp (e.resolve_left diagPos.ne'))

theorem exceptionNull (n : ℕ) :
    Measure.hausdorffMeasure ((2:ℝ)*(n+2)-1) (exceptional n)=0 := by
  have a : exceptional n ⊆ doubleDiagonal n '' Set.univ := by
    intro x h
    obtain ⟨p,q⟩ := h
    refine ⟨((x 0).1,(x (Fin.succ 0)).1,Fin.tail (Fin.tail x)),Set.mem_univ _,?_⟩
    change Fin.cons ((x 0).1,(x 0).1)
      (Fin.cons ((x (Fin.succ 0)).1,(x (Fin.succ 0)).1) (Fin.tail (Fin.tail x)))=x
    rw [diagonalCoord p,diagonalCoord q]
    exact (congrArg (fun v : Space (n+1) => (Fin.cons (x 0) v : Space (n+2))) (Fin.cons_self_tail (Fin.tail x))).trans (Fin.cons_self_tail x)
  have b : (Module.finrank ℝ (Core n):ℝ) < 2*(n+2)-1 := by
    simp only [Core,Module.finrank_prod,spaceDimension,Module.finrank_self]
    push_cast;linarith
  have c := (doubleDiagonal n).lipschitzWith.hausdorffMeasure_image_le
    (show (0:ℝ)≤2*(n+2)-1 by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) Set.univ
  rw [Real.hausdorffMeasure_of_finrank_lt b,Measure.coe_zero,Pi.zero_apply,mul_zero] at c
  exact le_antisymm ((measure_mono a).trans c) bot_le

#print axioms diagonalCoord
#print axioms exceptionNull
end BoxCount
