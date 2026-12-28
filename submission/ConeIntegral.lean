import SheetLimit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped Topology

variable {n : ℕ} {y : Ratios (n+2)}

def chartMass (y : Ratios (n+2)) (f : Weight (n+2)) :=
  (∫ z in wedge false, surfaceQuotient y f false z) +
  (∫ z in wedge true, surfaceQuotient y f true z)

theorem quotientMeas (y : Ratios (n+2)) (f : Weight (n+2)) (b : Bool) :
    Measurable (surfaceQuotient y f b) := by
  have c : Measurable (lineSlope y b) := by unfold lineSlope;fun_prop
  have e : Measurable (residue y b) := by
    have t := (formCont (tailY y)).measurable
    unfold residue;fun_prop
  have h : Measurable (rootAt y b) := e.neg.div c
  have j : Measurable (sheet y b) :=
    (placeCont b).measurable.comp (measurable_id.prodMk h)
  unfold surfaceQuotient
  fun_prop

theorem quotientInt (p : ∀ i, 0<y i) (f : Weight (n+2)) (b : Bool) :
    IntegrableOn (surfaceQuotient y f b) (wedge b) := by
  obtain ⟨C,c,w⟩ := chartDecay f
  have t := pivotPos p b
  apply (stripeInt.const_mul ((2*pivotY y b)⁻¹*C)).integrableOn.mono'
    (quotientMeas y f b).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (wedgeMeas b)] with z h
  rw [surfaceQuotient,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_abs,
    stripeValue b h,lineSlope,abs_mul,abs_of_pos (by positivity : 0<2*pivotY y b),mul_inv]
  apply (mul_le_mul_of_nonneg_left (w b z (rootAt y b z)) (by positivity :
    0≤ (2*pivotY y b)⁻¹ * |z.1.1|⁻¹)).trans
  exact le_of_eq (by ring)

theorem coneIntegral (h : 3≤n+2) (p : ∀ i, 0<y i) (f : Weight (n+2)) :
    oscillatoryMass y f = chartMass y f := by
  obtain ⟨ψ,e⟩ := unitProfile
  have t := tubeLimit h p f e
  simp_rw [halfSum (tubeInt y f ψ _)] at t
  exact tendsto_nhds_unique t ((sheetLimit p false f e).add (sheetLimit p true f e))

#print axioms quotientMeas
#print axioms quotientInt
#print axioms coneIntegral
end BoxCount
