import FlowProduct

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)} {b N M β : ℝ}


def betaAt (n : ℕ) := 1+smallExponent (n+2)

theorem betaInterval (n : ℕ) : 1<betaAt n ∧ betaAt n<2 := by
  have p : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  have u : smallExponent (n+2)≤1/4 := by
    unfold smallExponent
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  unfold betaAt
  constructor <;> linarith

def heightWord (n : ℕ) (N : ℝ) : ProductCode n N :=
  (fun _ => (false,none),(false,none))

theorem normalizedBasic (x : Ratios (n+1)) (h : 1≤N) :
    Continuous (normalized x N (betaAt n)) ∧ ∀ t, 0<normalized x N (betaAt n) t := by
  have k := heightBasic h (betaInterval n).1.le (betaInterval n).2.le
  constructor
  · exact (continuous_finsetProd _ (fun i =>
      fun _ => k.1.comp (continuous_id.mul (continuous_const (y:=x i))))).mul k.1
  · exact fun t => mul_pos (prod_pos (fun i _ => (k.2.2 (t*x i)).1)) (k.2.2 t).1

theorem normalizedCast (x : Ratios (n+1)) (N t : ℝ) :
    testProduct (decodeFactors (heightWord n N)) (readLetter (heightWord n N).2) t x =
      (normalized x N (betaAt n) t : ℂ) := by
  rw [normalized,Complex.ofReal_mul,Complex.ofReal_prod]
  rfl

theorem normalizedEarly (x : Ratios (n+1)) (h : 1≤N) (a : ℝ) :
    earlyScore (decodeFactors (heightWord n N)) (readLetter (heightWord n N).2) a 1 x =
      ∫ t in a..1, normalized x N (betaAt n) t := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [normalizedCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ((normalizedBasic x h).2 _)]

def heightMean (n : ℕ) (N : ℝ) := ∫ t in (0:ℝ)..1, heightTest N (betaAt n) t

theorem meanIdentity (n : ℕ) (N : ℝ) :
    productMean (decodeFactors (heightWord n N)) (readLetter (heightWord n N).2) =
      ((heightMean n N ^ (n+2):ℝ):ℂ) := by
  have p : coefficient (liftHeight N (smallExponent (n+2))) 0=(heightMean n N:ℂ) := by
    rw [zeroCoeff,heightMean,←intervalIntegral.integral_ofReal]
    rfl
  change (∏ _i : Fin (n+1), coefficient (liftHeight N (smallExponent (n+2))) 0) *
    coefficient (liftHeight N (smallExponent (n+2))) 0 = _
  rw [p,prod_const,card_univ,Fintype.card_fin,←pow_succ,Complex.ofReal_pow]

theorem normalizedLong (x : Ratios (n+1)) (N T : ℝ) :
    ‖deviation (decodeFactors (heightWord n N)) (readLetter (heightWord n N).2) 1 T x‖ =
      |(∫ t in (1:ℝ)..T, normalized x N (betaAt n) t)-(T-1)*heightMean n N^(n+2)| := by
  simp only [deviation,normalizedCast,meanIdentity,intervalIntegral.integral_ofReal,
    Complex.real_smul,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

#print axioms betaInterval
#print axioms normalizedBasic
#print axioms normalizedCast
#print axioms normalizedEarly
#print axioms meanIdentity
#print axioms normalizedLong
end BoxCount
