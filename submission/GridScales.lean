import FamilyTail
import Pointwise

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def startTime (l : ℕ) : ℝ := 1/2^⌈(11:ℝ)/10*l⌉₊
def timeStep (n l : ℕ) : ℝ := 1/2^(meshBlock (n+1)*l)
def depthAt (n l : ℕ) := ⌈((n:ℝ)+1/10)*l⌉₊+meshBlock (n+1)*l

theorem roundPower {t : ℝ} (ht : 0≤t) (l : ℕ) :
    (2:ℝ)^⌈t*l⌉₊ ≤ 2*((2:ℝ)^l)^t := by
  rw [←Real.rpow_natCast,←Real.rpow_natCast_mul (by norm_num)]
  have e : (2:ℝ)*(2:ℝ)^((l:ℝ)*t) = (2:ℝ)^((l:ℝ)*t+1) := by
    rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]
  rw [e]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith [(Nat.ceil_lt_add_one (by positivity : 0≤t*l))]

theorem stepSize (n l : ℕ) :
    2^depthAt n l*timeStep n l = (2:ℝ)^⌈((n:ℝ)+1/10)*l⌉₊ := by
  rw [depthAt,timeStep,pow_add]
  field_simp

theorem depthBound (n : ℕ) :
    ∃ V : ℝ, 0<V ∧ ∀ l : ℕ, (depthAt n l:ℝ)+1≤V*((2:ℝ)^l)^((1:ℝ)/4) := by
  let W := (n:ℝ)+1/10+(meshBlock (n+1):ℝ)
  have w : 0<W := by unfold W;positivity
  have p : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨W*(4/Real.log 2)+2,by positivity,?_⟩
  intro l
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  have q := Real.one_le_rpow h (by norm_num : (0:ℝ)≤1/4)
  have e := Real.log_le_sub_one_of_pos (by positivity : 0<((2:ℝ)^l)^((1:ℝ)/4))
  rw [Real.log_rpow (by positivity),Real.log_pow] at e
  have u : (l:ℝ) ≤ 4/Real.log 2*((2:ℝ)^l)^((1:ℝ)/4) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    linarith
  have r : (depthAt n l:ℝ)+1≤W*l+2 := by
    unfold depthAt W
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0≤((n:ℝ)+1/10)*l)]
  apply r.trans
  linarith only [mul_le_mul_of_nonneg_left u w.le,q]

#print axioms roundPower
#print axioms stepSize
#print axioms depthBound
end BoxCount
