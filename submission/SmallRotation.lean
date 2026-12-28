import CircleConstant

open MeasureTheory Filter Finset
namespace BoxCount

def rotationQ (x : ℚ) : PairQ := (1-x^2,x)
def rotateQ (m : ℕ) (x : ℚ) : PairQ :=
  prodQ (n:=m) fun _ => rotationQ (x/m)

theorem rotationSize {x : ℚ} (h : |(x:ℝ)|≤1) :
    ‖embedQ (rotationQ x)‖≤1 := by
  have e : (x:ℝ)^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [embedQ,rotationQ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Rat.cast_sub,
    Rat.cast_pow,Rat.cast_one]
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (x:ℝ))]

theorem rotationError {x : ℚ} (h : |(x:ℝ)|≤1) :
    ‖Complex.exp (Complex.I*((x:ℝ):ℂ))-embedQ (rotationQ x)‖ ≤ 2*(x:ℝ)^2 := by
  let z := Complex.I*((x:ℝ):ℂ)
  have v : ‖z‖=|(x:ℝ)| := by
    rw [show z=Complex.I*((x:ℝ):ℂ) from rfl,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
  have e : embedQ (rotationQ x) = 1+z-(((x:ℝ)^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp [embedQ,rotationQ,z,sq,Complex.mul_re,Complex.mul_im]
  have u := Complex.norm_exp_sub_one_sub_id_le (v.le.trans h)
  rw [v,sq_abs] at u
  rw [e]
  change ‖Complex.exp z - _‖≤_
  rw [show Complex.exp z-(1+z-(((x:ℝ)^2:ℝ):ℂ))=
      Complex.exp z-1-z+(((x:ℝ)^2:ℝ):ℂ) by ring]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  linarith

theorem rotateAccuracy {m : ℕ} (p : 8≤m) {x : ℚ} (u : |(x:ℝ)|≤8) :
    ‖Complex.exp (Complex.I*((x:ℝ):ℂ))-embedQ (rotateQ m x)‖≤128/(m:ℝ) := by
  have g : (8:ℝ)≤m := by exact_mod_cast p
  have v : (0:ℝ)<m := by linarith
  let y := x/m
  let z := Complex.I*((y:ℝ):ℂ)
  have h : (y:ℝ)=(x:ℝ)/m := by simp [y]
  have a : |(y:ℝ)|≤1 := by
    rw [h,abs_div,abs_of_pos v,div_le_one v]
    linarith
  have r : ‖Complex.exp z‖=1 := by
    unfold z;rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  have w := productDifference (n:=m) (by norm_num : (0:ℝ)≤1)
    (by positivity : 0≤2*(y:ℝ)^2) (fun _ => Complex.exp z)
    (fun _ => embedQ (rotationQ y)) 1 (by simp)
    (fun _ => r.le) (fun _ => rotationSize a) (fun _ => rotationError a)
  simp only [prod_const,card_univ,Fintype.card_fin,mul_one,one_pow] at w
  have j : (m:ℂ)*z = Complex.I*((x:ℝ):ℂ) := by
    unfold z
    rw [h]
    push_cast
    have t : (m:ℂ)≠0 := by exact_mod_cast (by omega : m≠0)
    field_simp
  rw [rotateQ,prodEmbed,prod_const,card_univ,Fintype.card_fin,←j,Complex.exp_nat_mul]
  apply w.trans
  rw [h]
  have e : (x:ℝ)^2≤8^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) u 2
  field_simp
  linarith

#print axioms rotationSize
#print axioms rotationError
#print axioms rotateAccuracy
end BoxCount
