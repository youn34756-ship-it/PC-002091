import ConeCoverage

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {y : Ratios (n+2)}

def getU (n : ℕ) : Chart n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space n)).comp (ContinuousLinearMap.fst ℝ (Core n) ℝ)

def getT (n : ℕ) : Chart n →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Space n)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space n)).comp (ContinuousLinearMap.fst ℝ (Core n) ℝ))

def getZ (n : ℕ) : Chart n →L[ℝ] Space n :=
  (ContinuousLinearMap.snd ℝ ℝ (Space n)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Space n)).comp (ContinuousLinearMap.fst ℝ (Core n) ℝ))

def getW (n : ℕ) : Chart n →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Core n) ℝ

def slopeD (y : Ratios (n+2)) (b : Bool) :=
  (2*pivotY y b) • getU n

def residueD (y : Ratios (n+2)) (b : Bool) (z : Chart n) :=
  (2*pivotY y (!b)*z.2) • getT n + z.1.2.1 • ((2*pivotY y (!b)) • getW n) +
    ((boxQ (tailY y)).diff z.1.2.2).comp (getZ n)

theorem lineD (y : Ratios (n+2)) (b : Bool) (z : Chart n) :
    HasFDerivAt (lineSlope y b) (slopeD y b) z :=
  (getU n).hasFDerivAt.const_mul _

theorem remD (y : Ratios (n+2)) (b : Bool) (z : Chart n) :
    HasFDerivAt (residue y b) (residueD y b z) z := by
  exact (((getW n).hasFDerivAt.const_mul (2*pivotY y (!b))).fun_mul (getT n).hasFDerivAt).add
    (((boxQ (tailY y)).correct _).comp z (getZ n).hasFDerivAt)

theorem rootD (p : ∀ i, 0<y i) (b : Bool) {z : Chart n} (e : z.1.1≠0) :
    DifferentiableAt ℝ (rootAt y b) z ∧ ∀ h : Chart n,
      lineSlope y b z * fderiv ℝ (rootAt y b) z h =
        -(2*pivotY y b*rootAt y b z*h.1.1 + 2*pivotY y (!b)*z.2*h.1.2.1 +
          2*pivotY y (!b)*h.2*z.1.2.1 + (boxQ (tailY y)).diff z.1.2.2 h.1.2.2) := by
  have u := slopeNonzero p b e
  have i := (hasDerivAt_inv u).comp_hasFDerivAt z (lineD y b z)
  have t := (remD y b z).neg.fun_mul i
  have j : rootAt y b = fun w => (-residue y b) w * ((fun a : ℝ => a⁻¹) ∘ lineSlope y b) w :=
    funext fun _ => div_eq_mul_inv _ _
  refine ⟨by rw [j];exact t.differentiableAt,?_⟩
  intro h
  rw [j,t.fderiv]
  simp only [Pi.neg_apply,Function.comp_apply,add_apply,
    smul_apply,neg_apply,smul_eq_mul,residueD,slopeD,
    ContinuousLinearMap.comp_apply]
  change _ * (-residue y b z * (-_ * (2*pivotY y b*h.1.1)) + _ *
    -((2*pivotY y (!b)*z.2)*h.1.2.1 + z.1.2.1*(2*pivotY y (!b)*h.2) +
      (boxQ (tailY y)).diff z.1.2.2 h.1.2.2)) = _
  field_simp
  ring

#print axioms lineD
#print axioms remD
#print axioms rootD
end BoxCount
