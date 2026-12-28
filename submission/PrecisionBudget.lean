import ScoreProgram

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def sizeAt (l : ℕ) : ℝ := 26*((2:ℝ)^l)^2
def lipAt (l : ℕ) : ℝ := (2+200*Real.pi)*((2:ℝ)^l)^4
def errorAt (n l : ℕ) (A : ℝ) :=
  roundCost (n+1) (sizeAt l) (lipAt l) A (timeStep n l)

theorem budgetEventually (n : ℕ) {A : ℝ} (hA : 1≤A) :
    ∀ᶠ l in atTop, 3*(errorAt n l A+timeStep n l)*rangeBound n l≤1 := by
  let C := 9*((n:ℝ)+2)*26^(n+1)*((2+200*Real.pi)*A+2)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)] with l u
  let N := (2:ℝ)^l
  have h : 1≤N := one_le_pow₀ (by norm_num)
  have w : 0<N := by linarith
  have e : timeStep n l = 1/N^meshBlock (n+1) := by
    unfold timeStep N
    rw [←pow_mul,Nat.mul_comm]
  have j : C*N^(3*(n+1)+4)≤N^meshBlock (n+1) := by
    apply (mul_le_mul_of_nonneg_right u (by positivity : 0≤N^(3*(n+1)+4))).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ h (by unfold meshBlock;omega)
  let W := ((n:ℝ)+2)*(26*N^2)^(n+1)
  have g : 1≤W := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact one_le_pow₀ (by nlinarith)
  have b : 0≤timeStep n l := by unfold timeStep;positivity
  have r : errorAt n l A + timeStep n l ≤
      W*(((2+200*Real.pi)*A+2)*N^4)*timeStep n l := by
    have t := mul_le_mul_of_nonneg_right (show W+1≤W*(2*N^4) by
      nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) h) (by linarith : 0≤W)]) b
    have q : errorAt n l A = W*((2+200*Real.pi)*N^4*(A*timeStep n l)+timeStep n l) := by
      unfold errorAt roundCost sizeAt lipAt W N
      push_cast;ring
    rw [q]
    linarith only [t]
  have p : 0≤rangeBound n l := by unfold rangeBound;positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num :
    (0:ℝ)≤3)) p).trans
  apply le_trans _ ((div_le_one (by positivity)).mpr j)
  rw [e,rangeBound]
  change 3*(W*(((2+200*Real.pi)*A+2)*N^4)*(1/N^meshBlock (n+1)))*(3*N^(n+1)) ≤ _
  unfold W C
  rw [pow_add N (3*(n+1)), Nat.mul_comm 3 (n+1), pow_mul, mul_pow (26:ℝ),
    ←pow_mul N 2, Nat.mul_comm 2 (n+1),pow_mul]
  exact le_of_eq (by field_simp;ring)

theorem budgetUse {n l : ℕ} {A : ℝ} (a : 1≤A)
    (u : 3*(errorAt n l A+timeStep n l)*rangeBound n l≤1)
    {t : ℝ} (b : t≤rangeBound n l) :
    (errorAt n l A+timeStep n l)*t≤1 ∧ 2*errorAt n l A*t+timeStep n l≤1 := by
  have h : 0≤timeStep n l := by unfold timeStep;positivity
  have w : 0<A := by linarith
  have e : 0≤errorAt n l A := by unfold errorAt roundCost sizeAt lipAt;positivity
  have p := (earlyTimes n l).2.2
  have g := mul_le_mul_of_nonneg_left b e
  have r := mul_le_mul_of_nonneg_left b h
  have s := le_mul_of_one_le_right h p
  have v := mul_nonneg e (show 0≤rangeBound n l by linarith)
  constructor <;> linarith

#print axioms budgetEventually
#print axioms budgetUse
end BoxCount
