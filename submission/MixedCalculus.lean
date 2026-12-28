import QuadraticTwist

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mixedShift (u : E) (us : List E) (f : E → F) :
    mixed (u::us) f = shiftDiff u (mixed us f) := by
  induction us generalizing f with
  | nil => rfl
  | cons v vs ih =>
    rw [mixed,mixed,mixed,←ih,mixed]
    have w : shiftDiff v (shiftDiff u f) = shiftDiff u (shiftDiff v f) := by
      funext x
      simp only [shiftDiff,add_right_comm x v u]
      abel
    rw [w]

theorem mixedD {f : E → F} {g : E → E →L[ℝ] F} (h : ∀ x, HasFDerivAt f (g x) x)
    (us : List E) (x : E) : HasFDerivAt (mixed us f) (mixed us g x) x := by
  induction us generalizing x with
  | nil => exact h x
  | cons u us ih =>
    rw [mixedShift,mixedShift]
    have e : HasFDerivAt (fun y => y+u) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const u
    exact ((ih (x+u)).comp x e).sub (ih x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mixedAdd (us : List E) (f g : E → F) (x : E) :
    mixed us (fun y => f y+g y) x = mixed us f x + mixed us g x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [mixedShift,mixedShift,mixedShift]
    simp only [shiftDiff,ih]
    abel

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem mixedSmul [NormedSpace ℂ F] (us : List E) (c : ℂ) (f : E → F) (x : E) :
    mixed us (fun y => c • f y) x = c • mixed us f x := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    rw [mixedShift,mixedShift]
    simp only [shiftDiff,ih,smul_sub]

theorem gradientStep {f : E → F} {g : E → E →L[ℝ] F} (h : ∀ x, HasFDerivAt f (g x) x)
    (a : ℕ) {B : ℝ} (v : ∀ y, ‖g y‖*(1+‖y‖)^a ≤ B)
    (x u : E) (p : ‖u‖≤1) :
    ‖shiftDiff u f x‖*(1+‖x‖)^a ≤ B*2^a*‖u‖ := by
  let S := Metric.closedBall x 1
  have w (y : E) (hy : y∈S) : ‖fderiv ℝ f y‖≤B*2^a/(1+‖x‖)^a := by
    rw [(h y).fderiv,le_div_iff₀ (by positivity)]
    have e : ‖x-y‖≤1 := by rw [←dist_eq_norm,dist_comm];exact hy
    have r : 1+‖x‖≤2*(1+‖y‖) := by linarith [norm_sub_norm_le x y,norm_nonneg y]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r a) (norm_nonneg _)).trans
    rw [mul_pow,mul_comm ((2:ℝ)^a),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (v y) (by positivity)
  have z : x+u∈S := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using p
  have t := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (h y).differentiableAt) w (Metric.mem_closedBall_self zero_le_one) z
  rw [add_sub_cancel_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at t
  exact t

#print axioms mixedShift
#print axioms mixedD
#print axioms mixedAdd
#print axioms mixedSmul
#print axioms gradientStep
end BoxCount
