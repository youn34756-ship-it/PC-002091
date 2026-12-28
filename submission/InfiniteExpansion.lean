import PhysicalMass

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped FourierTransform

variable {n : ℕ} {b : ℝ} {x : Ratios (n+1)}

def terms {d : ℕ} (f : Weight d) (ψ : Profile) (M L : ℝ) (mass : ℂ) :=
  ψ 0*(M:ℂ)^d*signIntegral f + (M:ℂ)^(2*d-2)/L*(∫ t, ψ t)*mass

theorem truncatedCost (hn : 2≤n) (p : ∀ i, 0<x i) (q : 0<b) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ M L a : ℝ, 1≤M → 1≤L → M^((9:ℝ)/10)/2≤M^2*a →
    ‖truncateAt n (sector (ratios x b)) f (normalize q ψ) M L a -
      terms f ψ M L (oscillatoryMass (Fin.cons b x) f)‖ ≤ C*countScale n M L := by
  have pos (i) : 0<sector (ratios x b) i := by
    cases i using Fin.cases with
    | zero => simp [sector]
    | succ i => simpa [sector,ratios] using div_pos (p i) q
  obtain ⟨C,c,v⟩ := completeVolume (by omega : 3≤n+2) pos f (𝓕 (normalize q ψ))
  refine ⟨C,c,?_⟩
  intro M L a m l r
  have u : 0<M := by linarith
  have z : 0<L := by linarith
  have j : normalize q ψ 0 = ψ 0 := by change ψ (b*0)=_;rw [mul_zero]
  rw [truncateAt,terms,j,mul_assoc (ψ 0),add_sub_add_left_eq_sub,
    show 2*(n+2)-2=n+2+n by omega,pow_add _ (n+2) n,←mul_assoc ((M:ℂ)^(n+2)/L),
    div_mul_eq_mul_div,mul_assoc _ (∫ t, ψ t),←physicalMass x q,←mul_sub,norm_mul,norm_div,norm_mul,
    norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos u,abs_of_pos z]
  apply (mul_le_mul_of_nonneg_left (v M L a m l r) (by positivity : 0≤M^(n+2)*M^n/L)).trans
  rw [countScale,escapePower,Real.rpow_sub u,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem infiniteExpansion (hn : 2≤n) (p : ∀ i, 0<x i) (q : 0<b)
    (g : arithmeticCondition (ratios x b)) (f : Weight (n+2)) (ψ : Profile) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ M : ℝ in atTop, ∀ L : ℝ, 1≤L → L≤M^n →
    ‖weightedCount (Fin.cons b x) f ψ M L -
      terms f ψ M L (oscillatoryMass (Fin.cons b x) f)‖ ≤ C*countScale n M L := by
  obtain ⟨A,a,h⟩ := physicalCount hn p q g f ψ
  obtain ⟨B,w,t⟩ := truncatedCost hn p q f ψ
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with M i m
  obtain ⟨r,_,s,_,v⟩ := i
  intro L e k
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (v L e k) (t M L r m e s))

#print axioms truncatedCost
#print axioms infiniteExpansion
end BoxCount
