import CompleteVolume

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform

variable {n : ℕ} {b : ℝ}

theorem realFormScale (x : Ratios (n+1)) (p : 0<b) (v : Space (n+2)) :
    (boxQ (Fin.cons b x)).value v=b*(boxQ (sector (ratios x b))).value v := by
  simp only [boxQ,mul_sum]
  apply sum_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => simp [sector]
  | succ i => simp [sector,ratios];field_simp

theorem physicalMass (x : Ratios (n+1)) (p : 0<b) (f : Weight (n+2)) (ψ : Profile) :
    𝓕 (normalize p ψ) 0 * oscillatoryMass (sector (ratios x b)) f =
      (∫ t, ψ t)*oscillatoryMass (Fin.cons b x) f := by
  have u : oscillatory (Fin.cons b x) f = fun t => oscillatory (sector (ratios x b)) f (b*t) := by
    funext t
    apply integral_congr_ae
    filter_upwards with v
    rw [twist,twist,realFormScale x p,mul_left_comm t b,mul_assoc]
  rw [transformZero,oscillatoryMass,oscillatoryMass,u,Measure.integral_comp_mul_left]
  change (∫ t, ψ (b*t))*_ = _
  rw [Measure.integral_comp_mul_left (fun t => ψ t),Complex.real_smul,Complex.real_smul]
  ring

#print axioms realFormScale
#print axioms physicalMass
end BoxCount
