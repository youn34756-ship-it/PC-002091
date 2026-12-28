import RemoveFactor

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors n} {g : ℝ → ℂ}


theorem stepVariance {H : Factors (n+1)} (k : ∀ i, Controlled B (H i))
    (z : Controlled B g) (hA : 0≤A) (h : a<b) :
    (∫ x, ‖deviation H g a b x‖^2 ∂ratioLaw A (n+1)) ≤
      2*B*(∫ x, windowCost (rest H) g a b x ∂ratioLaw A n) +
      2*A*B*(∫ x, ‖deviation (rest H) g a b x‖^2 ∂ratioLaw A n) := by
  have u : Continuous (fun x => ‖deviation H g a b x‖^2) := (devCont k z a b).norm.pow 2
  have v := windowCont (F:=rest H) (fun i => k i.succ) z a b
  have w : Continuous (fun x => ‖deviation (rest H) g a b x‖^2) :=
    (devCont (F:=rest H) (fun i => k i.succ) z a b).norm.pow 2
  rw [headIntegral hA u,←boxLinear v w]
  apply integral_mono _ (lawInt (continuous_const.mul v |>.add (continuous_const.mul w)) _)
    (firstVariance k z hA h)
  simp only [intervalIntegral.integral_of_le hA]
  exact (pairInt (u.comp continuousPush) A 0 A).integral_prod_right

theorem longVariance (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) (ht : 1≤b-a) (ha : 1≤a) :
    (∫ x, ‖deviation F g a b x‖^2 ∂ratioLaw A n) ≤
      6*(b-a)*B*(8*(A+1)*B)^n := by
  have h : a<b := by linarith
  induction n with
  | zero =>
    simp only [deviation,testProduct,productMean,Finset.univ_eq_empty,prod_empty,one_mul,
      integral_const,smul_eq_mul,boxMass hA,pow_zero,mul_one]
    exact (oneFactorError h.le z hB).trans (by nlinarith)
  | succ n ih =>
    have l : ∀ i, Controlled B (rest F i) := fun i => k i.succ
    have q := energyLate l z hA hB h.le ha
    have w : (A+1)*B≤8*(A+1)*B := by gcongr;linarith
    have t : b-a+1≤2*(b-a) := by linarith
    have u : 0<b-a := by linarith
    have v : 0≤b-a+1 := by linarith
    apply (stepVariance k z hA h).trans
    apply le_trans (b:=2*B*((8*(A+1)*B)^n*(2*(b-a)*B)) +
      2*A*B*(6*(b-a)*B*(8*(A+1)*B)^n))
    · exact add_le_add (mul_le_mul_of_nonneg_left (q.trans (by gcongr)) (by positivity))
        (mul_le_mul_of_nonneg_left (ih l) (by positivity))
    · rw [pow_succ]
      have e : 0 ≤ (36*A+44)*B^2*(b-a)*(8*(A+1)*B)^n := by positivity
      linarith only [e]

theorem cubeVariance (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) (h : a≤b) (ha : 1≤a) :
    (∫ x, ‖deviation F g a b x‖^2 ∂ratioLaw A n) ≤
      6*(b-a)*B*(8*(A+1)*B)^n := by
  rcases le_total (b-a) 1 with d|d
  · exact shortVariance k z hA hB h ha d
  · exact longVariance k z hA hB d ha

#print axioms stepVariance
#print axioms longVariance
#print axioms cubeVariance
end BoxCount
