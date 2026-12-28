import SmallWindow

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem boxLinear {f g : Ratios n → ℝ} (c : Continuous f) (d : Continuous g)
    (u v A : ℝ) : (∫ x, u*f x + v*g x ∂ratioLaw A n) =
    u*(∫ x, f x ∂ratioLaw A n) + v*(∫ x, g x ∂ratioLaw A n) := by
  rw [integral_add ((lawInt c A).const_mul u) ((lawInt d A).const_mul v),
    integral_const_mul,integral_const_mul]

theorem energyLate (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) (h : a≤b) (ha : 1≤a) :
    (∫ x, windowCost F g a b x ∂ratioLaw A n) ≤
      ((A+1)*B)^n * ((b-a+1)*B) := by
  have w : 0<a := by linarith
  have u : 0≤b-a+1 := by linarith
  apply (averagedEnergy k z hA hB h w).trans
  have q : 1/a≤1 := (div_le_iff₀ w).mpr (by linarith)
  gcongr

theorem shortVariance (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) (h : a≤b) (ha : 1≤a) (ht : b-a≤1) :
    (∫ x, ‖deviation F g a b x‖^2 ∂ratioLaw A n) ≤
      6*(b-a)*B*(8*(A+1)*B)^n := by
  have ct : Continuous (fun x : Ratios n => B^n*B) := continuous_const
  have d := windowCont k z a b
  have q : Continuous (fun x => 2*(b-a)*windowCost F g a b x+2*(b-a)^2*(B^n*B)) :=
    (continuous_const.mul d).add continuous_const
  have y : Continuous (fun x => ‖deviation F g a b x‖^2) := (devCont k z a b).norm.pow 2
  apply (integral_mono (lawInt y A) (lawInt q A) (fun x =>
    smallError h (meanProdBound k z hB) (product_fixed (fun i => (k i).cont) z.cont x))).trans
  rw [boxLinear d ct,integral_const,smul_eq_mul,boxMass hA]
  have e := energyLate k z hA hB h ha
  have l : 0≤b-a := by linarith
  have u : b-a+1≤2 := by linarith
  have r : 0≤b-a+1 := by linarith
  have w : (A+1)*B ≤ 8*(A+1)*B := by gcongr; linarith
  have v : A*B ≤ 8*(A+1)*B := by gcongr; linarith
  rw [←mul_assoc (A^n),←mul_pow,pow_two (b-a)]
  apply le_trans (b:= 2*(b-a)*((8*(A+1)*B)^n*(2*B)) +
    2*((b-a)*1)*((8*(A+1)*B)^n*B))
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (e.trans (by gcongr)) (by positivity)
    · gcongr
  · exact le_of_eq (by ring)

#print axioms boxLinear
#print axioms energyLate
#print axioms shortVariance
end BoxCount
