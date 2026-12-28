import EuclideanGradient

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

abbrev Directions (n : ℕ) := Fin 3 ⊕ (Fin n × Bool)

def baseAxis : Directions n → Chart n
  | .inl i => if i=0 then ((1,0,0),0) else if i=1 then ((0,1,0),0) else ((0,0,0),1)
  | .inr j => ((0,0,vecAxis j.1 j.2),0)

def slopes (y : Ratios (n+2)) (b : Bool) (z : Chart n) (i : Directions n) :=
  fderiv ℝ (rootAt y b) z (baseAxis i)

def chartGram (y : Ratios (n+2)) (b : Bool) (z : Chart n) :
    Matrix (Directions n) (Directions n) ℝ :=
  1 + Matrix.replicateCol Unit (slopes y b z) * Matrix.replicateRow Unit (slopes y b z)

def areaFactor (y : Ratios (n+2)) (b : Bool) (z : Chart n) :=
  Real.sqrt (chartGram y b z).det

theorem chartDet (y : Ratios (n+2)) (b : Bool) (z : Chart n) :
    (chartGram y b z).det = 1+∑ i, (slopes y b z i)^2 := by
  rw [chartGram,Matrix.det_one_add_replicateCol_mul_replicateRow,dotProduct]
  simp only [sq]

theorem chartDetPos (y : Ratios (n+2)) (b : Bool) (z : Chart n) : 0<(chartGram y b z).det := by
  rw [chartDet];positivity

theorem tailPartial (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    (∑ j : Fin n × Bool, (lineSlope y b z * slopes y b z (.inr j))^2) =
    gradSq (tailY y) z.1.2.2 := by
  rw [Fintype.sum_prod_type,gradSq,((boxQ (tailY y)).correct _).fderiv]
  simp only [slopes,(rootD p b e).2,baseAxis,mul_zero,zero_mul,zero_add,neg_sq]

theorem headPartial (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    lineSlope y b z ^2 + (∑ j : Fin 3, (lineSlope y b z * slopes y b z (.inl j))^2) =
      4*(pivotY y b)^2*(z.1.1^2+(rootAt y b z)^2) +
        4*(pivotY y (!b))^2*(z.2^2+z.1.2.1^2) := by
  simp only [Fin.sum_univ_succ,slopes,(rootD p b e).2]
  norm_num [baseAxis,lineSlope]
  ring

#print axioms chartDet
#print axioms chartDetPos
#print axioms tailPartial
#print axioms headPartial
end BoxCount
