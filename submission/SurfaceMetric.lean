import ChartBasis

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

def areaMatrix (g : Chart n → Space (n+2)) (z : Chart n) :
    Matrix (Directions n) (Directions n) ℝ := fun i j =>
  spaceDot (fderiv ℝ g z (baseAxis i)) (fderiv ℝ g z (baseAxis j))

theorem sheetD (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    HasFDerivAt (sheet y b)
      ((frame n b).comp ((ContinuousLinearMap.id ℝ (Chart n)).prod
        (fderiv ℝ (rootAt y b) z))) z :=
  (frame n b).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (rootD p b e).1.hasFDerivAt)

theorem areaMatrixEq (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    areaMatrix (sheet y b) z = chartGram y b z := by
  ext i j
  rw [areaMatrix,(sheetD p b e).fderiv]
  change spaceDot (frame n b (baseAxis i,slopes y b z i)) (frame n b (baseAxis j,slopes y b z j))=_
  rw [frameDot]
  simp [chartGram,Matrix.add_apply,Matrix.mul_apply,Matrix.one_apply,chartOrthonormal]

theorem surfaceElement (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    DifferentiableAt ℝ (sheet y b) z ∧
    0<(areaMatrix (sheet y b) z).det ∧
    areaFactor y b z = Real.sqrt (areaMatrix (sheet y b) z).det := by
  rw [areaMatrixEq p b e]
  exact ⟨(sheetD p b e).differentiableAt,chartDetPos _ _ _,rfl⟩

#print axioms sheetD
#print axioms areaMatrixEq
#print axioms surfaceElement
end BoxCount
