import ProductEnergy

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem smallError (h : a≤b) {m : ℂ} (hm : ‖m‖^2≤B) (hg : Continuous g) :
    ‖(∫ t in a..b, g t) - (b-a) • m‖^2 ≤
      2*(b-a)*(∫ t in a..b, ‖g t‖^2)+2*(b-a)^2*B := by
  rcases h.eq_or_lt with rfl|h
  · simp
  rw [sub_eq_add_neg (∫ t in a..b, g t)]
  apply (splitNorm _ _).trans
  rw [norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [timeCS h hg,mul_le_mul_of_nonneg_left hm (sq_nonneg (b-a))]

theorem oneFactorError (h : a≤b) (z : Controlled B g) (hB : 0≤B) :
    ‖(∫ t in a..b, g t) - (b-a) • coefficient g 0‖^2 ≤ 6*B := by
  let n := ⌊b-a⌋₊
  have l : (n:ℝ)≤b-a := Nat.floor_le (by linarith)
  have r : b-a<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have p : a+n≤b := by linarith
  have e := z.period.intervalIntegral_add_zsmul_eq (n:ℤ) a (fun _ _ => z.cont.intervalIntegrable _ _)
  rw [z.period.intervalIntegral_add_eq a 0,zero_add,←zeroCoeff] at e
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one] at e
  have j : (∫ t in a..b, g t) - (b-a) • coefficient g 0 =
      (∫ t in a+n..b, g t) - (b-(a+n)) • coefficient g 0 := by
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (z.cont.intervalIntegrable (μ:=volume) a (a+n)) (z.cont.intervalIntegrable _ b),e]
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_natCast]
    ring
  rw [j]
  apply (smallError p ((meanBound z.cont).trans z.energy) z.cont).trans
  have s : b-(a+n)≤1 := by linarith
  have w : 0≤b-(a+n) := by linarith
  have d := (periodEnergy p z.period z.cont).trans
    (mul_le_mul_of_nonneg_left z.energy (by linarith))
  have v := d.trans (mul_le_mul_of_nonneg_right (show b-(a+n)+1≤2 by linarith) hB)
  calc
    _ ≤ 2*1*(2*B)+2*(1:ℝ)^2*B := by
      have k := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t => ‖g t‖^2) p (fun _ _ => sq_nonneg _)
      gcongr
    _ = _ := by ring

#print axioms smallError
#print axioms oneFactorError
end BoxCount
