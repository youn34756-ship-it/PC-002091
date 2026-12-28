import HalfIntegral

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

def pivotY (y : Ratios (n+2)) (b : Bool) :=
  if b then y (Fin.succ 0) else y 0

def tailY (y : Ratios (n+2)) : Ratios n := fun i => y i.succ.succ

def lineSlope (y : Ratios (n+2)) (b : Bool) (z : Chart n) := 2*pivotY y b*z.1.1

def residue (y : Ratios (n+2)) (b : Bool) (z : Chart n) :=
  2*pivotY y (!b)*z.2*z.1.2.1 + (boxQ (tailY y)).value z.1.2.2

def rootAt (y : Ratios (n+2)) (b : Bool) (z : Chart n) :=
  -residue y b z / lineSlope y b z

def sheet (y : Ratios (n+2)) (b : Bool) (z : Chart n) := place b z (rootAt y b z)

theorem pivotPos (p : ∀ i, 0<y i) (b : Bool) : 0<pivotY y b := by
  unfold pivotY;split <;> exact p _

theorem slopeNonzero (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    lineSlope y b z ≠ 0 :=
  mul_ne_zero (mul_pos (by norm_num) (pivotPos p b)).ne' e

theorem lineFormula (y : Ratios (n+2)) (b : Bool) (z : Chart n) (v : ℝ) :
    (boxQ y).value (place b z v)=lineSlope y b z*v+residue y b z := by
  simp only [boxQ,place,together,lineSlope,residue,tailY]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  cases b <;> simp only [pivotY,exchange,Fin.cons_zero,Fin.cons_succ,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,ite_false,ite_true,rotateForm] <;> ring

theorem rootFormula (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) (v : ℝ) :
    (boxQ y).value (place b z v) = lineSlope y b z*(v-rootAt y b z) := by
  rw [lineFormula,rootAt,mul_sub,mul_div_cancel₀ _ (slopeNonzero p b e),sub_neg_eq_add]

theorem sheetCone (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    (boxQ y).value (sheet y b z)=0 := by rw [sheet,rootFormula p b e,sub_self,mul_zero]

#print axioms pivotPos
#print axioms slopeNonzero
#print axioms lineFormula
#print axioms rootFormula
#print axioms sheetCone
end BoxCount
