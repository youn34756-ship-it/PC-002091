import GraphMetric

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

theorem gradientDet (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    gradSq y (sheet y b z)=lineSlope y b z^2 * (chartGram y b z).det := by
  rw [sheet,rotatedGradient,chartDet,mul_add (lineSlope y b z^2),mul_one,mul_sum]
  simp_rw [←mul_pow]
  rw [Fintype.sum_sum_type,←add_assoc,headPartial p b e,tailPartial p b e]

theorem normalFactor (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    gradientSize y (sheet y b z)=|lineSlope y b z| * areaFactor y b z := by
  rw [gradientSize,gradientDet p b e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,areaFactor]

theorem areaPos (y : Ratios (n+2)) (b : Bool) (z : Chart n) : 0<areaFactor y b z :=
  Real.sqrt_pos.mpr (chartDetPos y b z)

theorem normalPos (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    0<gradientSize y (sheet y b z) := by
  rw [normalFactor p b e]
  exact mul_pos (abs_pos.mpr (slopeNonzero p b e)) (areaPos _ _ _)

def coneIntegrand (y : Ratios (n+2)) (f : Weight (n+2)) (x : Space (n+2)) :=
  f x / (gradientSize y x : ℂ)

theorem graphArea (p : ∀ i, 0<y i) (f : Weight (n+2)) (b : Bool) {z : Chart n}
    (e : z.1.1≠0) :
    areaFactor y b z • coneIntegrand y f (sheet y b z) = surfaceQuotient y f b z := by
  rw [coneIntegrand,normalFactor p b e,surfaceQuotient,Complex.real_smul,Complex.ofReal_mul,
    div_eq_mul_inv,mul_inv_rev,mul_left_comm,←mul_assoc (areaFactor y b z:ℂ),mul_inv_cancel₀
      (by exact_mod_cast (areaPos y b z).ne'),one_mul,mul_comm]

#print axioms gradientDet
#print axioms normalFactor
#print axioms areaPos
#print axioms normalPos
#print axioms graphArea
end BoxCount
