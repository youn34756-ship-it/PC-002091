import PrefixGrid

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {A B a b : ℝ} {F : Factors (n+1)} {g : ℝ → ℂ}


theorem prefixAverage (k : ∀ i, Controlled B (F i)) (z : Controlled B g)
    (hA : 0≤A) (hB : 0≤B) {h : ℝ} (hh : 0≤h) (m : ℕ) (ha : 1≤a) :
    (∫ x, prefixCost F g h m a x ∂ratioLaw A (n+1)) ≤
      (m+1:ℝ)^2 * (2^m*h) * (6*(8*(A+1))^(n+1)*B^(n+2)) := by
  unfold prefixCost
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (treeAverage k z hA hB hh m ha) (by positivity :
    0≤(m:ℝ)+1)).trans
  simp only [mul_pow,pow_succ B]
  exact le_of_eq (by ring)

def validProduct (N : ℝ) (F : Factors (n+1)) (g : ℝ → ℂ) :=
  (∀ i, testFunction N (smallExponent (n+2)) (F i)) ∧
    testFunction N (smallExponent (n+2)) g

theorem twoRanges (hn : 2≤n) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → ∀ (F : Factors (n+1)) (g : ℝ → ℂ), validProduct N F g →
      (∀ a : ℝ, 0<a → a≤1 → earlyAverage F g a 1 A ^ 2 ≤
        C*N^((1:ℝ)/250)*(1/a)^n) ∧
      (∀ a b : ℝ, 1≤a → a≤b →
        (∫ x, ‖deviation F g a b x‖^2 ∂ratioLaw A (n+1)) ≤
          (b-a)*(C*N^((1:ℝ)/250))) ∧
      (∀ h : ℝ, 0≤h → ∀ m : ℕ, (∫ x, prefixCost F g h m 1 x ∂ratioLaw A (n+1)) ≤
        (m+1:ℝ)^2*(2^m*h)*(C*N^((1:ℝ)/250))) := by
  obtain ⟨C,hc,q⟩ := commonControl (show 0<n+2 by omega)
  let D := 8*(A*(A+1))^(n+1)
  let R := 6*(8*(A+1))^(n+1)
  have d : 0<D := by unfold D;positivity
  have r : 0<R := by unfold R;positivity
  refine ⟨(D+R)*C,by positivity,?_⟩
  intro N hN F g test
  obtain ⟨B,hB,c,w⟩ := q N hN
  have k : ∀ i, Controlled B (F i) := fun i => w _ (test.1 i)
  have z := w _ test.2
  have u : R*B^(n+2)≤(D+R)*C*N^((1:ℝ)/250) := by
    rw [mul_assoc (D+R)]
    exact mul_le_mul (by linarith) c (by positivity) (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro a ha ha'
    apply (earlyRange k z hA hB hn ha ha').trans
    rw [mul_assoc (D+R)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (show D≤D+R by linarith) c (by positivity) (by positivity)) (by positivity)
  · intro a b ha hb
    apply (cubeVariance k z hA.le hB hb ha).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hb))
    unfold R
    rw [mul_pow (8*(A+1)),pow_succ B (n+1)]
    exact le_of_eq (by ring)
  · intro h hh m
    exact (prefixAverage k z hA.le hB hh m le_rfl).trans
      (mul_le_mul_of_nonneg_left u (by positivity))

#print axioms prefixAverage
#print axioms twoRanges
end BoxCount
