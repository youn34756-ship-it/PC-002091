import Energy

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem multiplicitySaving {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, 1≤C ∧ ∀ (R : ℕ) (n : ℤ), n∈bands R → n≠0 →
       (multiplicity (squarePairs R) n:ℝ) ≤ C*((R:ℝ)^2)^e := by
  obtain ⟨C,c,b⟩ := divisorSaving he
  refine ⟨2*C,by linarith,?_⟩
  intro R n u h
  have a : (n.natAbs:ℝ)≤(R:ℝ)^2 := by
    have hn : (n.natAbs:ℤ)≤(R:ℤ)^2 := by
      have := mem_Icc.mp u;omega
    exact_mod_cast hn
  have t := b n.natAbs (by omega)
  have r := Real.rpow_le_rpow (by positivity) a he.le
  have z : (multiplicity (squarePairs R) n:ℝ) ≤ 2*n.natAbs.divisors.card := by
    exact_mod_cast nonzeroModes _ h
  apply z.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left r (by linarith))) (by norm_num)

theorem polyEnergy {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, 1≤C ∧ ∀ (R : ℕ) (a : ModePair → ℂ) (A : ℝ),
      (∀ z ∈ squarePairs R, ‖a z‖≤A) →
      (∫ x in (0:ℝ)..1, ‖poly (squarePairs R) a x‖^2) ≤
      (4+C*((R:ℝ)^2)^e)*((2*R+1)*A)^2 := by
  obtain ⟨C,c,b⟩ := multiplicitySaving he
  refine ⟨C,c,?_⟩
  intro R a A ha
  have cp : 0≤C := by linarith
  have t := countSquares (by positivity) (b R)
  rw [boxParseval ha,mul_pow,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (sq_nonneg A))
  rw [sum_mul]
  apply sum_le_sum
  intro n _
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (coeffBound ha n) _

def phase (s : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*s)

def weight (N : ℝ) (R : ℕ) (a b : ℤ) (z : ModePair) : ℂ :=
  (N:ℂ)⁻¹ * phase (((a:ℝ)*z.1+b*z.2)/(2*R+1))

def trigTest (N : ℝ) (R : ℕ) (a b : ℤ) := poly (squarePairs R) (weight N R a b)

theorem wave_phase (n : ℤ) (s : ℝ) : wave n s = phase (n*s) := by
  rw [wave,fourier_coe_apply,phase]
  push_cast
  congr 1;ring

theorem trigTest_eq (N : ℝ) (R : ℕ) (a b : ℤ) (s : ℝ) :
    trigTest N R a b s=(N:ℂ)⁻¹ * ∑ z ∈ squarePairs R,
      phase (((a:ℝ)*z.1+b*z.2)/(2*R+1)+(frequency z:ℝ)*s) := by
  rw [trigTest,poly,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [weight,wave_phase,mul_assoc]
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem weight_size {N : ℝ} (h : 0<N) (R : ℕ) (a b : ℤ) (z : ModePair) :
    ‖weight N R a b z‖ = 1/N := by
  have p (s : ℝ) : ‖phase s‖=1 := by simpa only [wave_phase,Int.cast_one,one_mul] using norm_wave 1 s
  rw [weight,norm_mul,p,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,one_div]

#print axioms multiplicitySaving
#print axioms polyEnergy
#print axioms wave_phase
#print axioms trigTest_eq
#print axioms weight_size
end BoxCount
