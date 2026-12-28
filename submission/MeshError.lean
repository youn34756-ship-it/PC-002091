import ScoreVariation

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def rangeBound (n l : ℕ) : ℝ := 3*((2:ℝ)^l)^(n+1)

theorem timeCap (n l : ℕ) :
    1+2^depthAt n l*timeStep n l ≤ rangeBound n l := by
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have p := one_le_pow₀ h (n:=n+1)
  have u : ((2:ℝ)^l)^((n:ℝ)+1/10) ≤ ((2:ℝ)^l)^(n+1) := by
    rw [←Real.rpow_natCast _ (n+1)]
    exact Real.rpow_le_rpow_of_exponent_le h (by push_cast;linarith)
  rw [stepSize,rangeBound]
  linarith [roundPower (show (0:ℝ)≤n+1/10 by positivity) l]

theorem meshError (n : ℕ) :
    ∀ᶠ l in atTop, variation (n+1) (2^l) (rangeBound n l) (timeStep n l)*rangeBound n l≤1 := by
  let C := 9*((n:ℝ)+1)*25^(n+1)*(2+200*Real.pi)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)] with l u
  let N := (2:ℝ)^l
  have h : 1≤N := one_le_pow₀ (by norm_num)
  have w : 0<N := by linarith
  have e : timeStep n l = 1/N^meshBlock (n+1) := by
    unfold timeStep N
    rw [←pow_mul,Nat.mul_comm]
  rw [e,rangeBound,variation]
  change ((↑(n+1:ℕ):ℝ)*(25*N^2)^(n+1)*((2+200*Real.pi)*N^4*
    (3*N^(n+1)*(1/N^meshBlock (n+1)))))*(3*N^(n+1))≤1
  have j : C*N^(4*(n+1)+4)≤N^meshBlock (n+1) := by
    apply (mul_le_mul_of_nonneg_right u (by positivity : 0≤N^(4*(n+1)+4))).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ h (by unfold meshBlock;omega)
  apply le_trans (b:=C*N^(4*(n+1)+4)/N^meshBlock (n+1))
  · unfold C
    push_cast
    rw [pow_add N (4*(n+1)), Nat.mul_comm 4 (n+1), pow_mul, mul_pow (25:ℝ),←pow_mul N 2, Nat.mul_comm 2 (n+1), pow_mul]
    exact le_of_eq (by field_simp;ring)
  · exact (div_le_one (by positivity)).mpr j

theorem levelLarge {n : ℕ} (hn : 2≤n) :
    ∀ᶠ l : ℕ in atTop, 3≤scoreLevel n (2^l) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop 6)] with l u
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  have v := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l))
    (show (1:ℝ)≤n-1/4 by linarith)
  rw [Real.rpow_one] at v
  unfold scoreLevel
  linarith

#print axioms timeCap
#print axioms meshError
#print axioms levelLarge
end BoxCount
