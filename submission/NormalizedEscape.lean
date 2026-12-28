import HeightProduct

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)} {b N M β : ℝ}


def upperTime (n l : ℕ) : ℝ := 2^⌈((n:ℝ)+1/10)*l⌉₊

def testLimits (x : Ratios (n+1)) :=
  ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
    earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
    ∀ t : ℝ, 1≤t → t≤1+upperTime n l →
      ‖deviation (decodeFactors w) (readLetter w.2) 1 t x‖ ≤ 3*threshold n l

theorem heightMeanBound (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℝ, 1≤N → heightMean n N^(n+2)≤C := by
  have p := betaInterval n
  obtain ⟨C,c,r⟩ := firstMoment (by linarith [p.1] : 0≤betaAt n) p.2
  refine ⟨C^(n+2),by positivity,?_⟩
  intro N h
  have u : 0≤heightMean n N := intervalIntegral.integral_nonneg (by norm_num)
    (fun t _ => ((heightBasic h p.1.le p.2.le).2.2 t).1.le)
  exact pow_le_pow_left₀ u (r N h) _

theorem normalizedEscape (d : testLimits x) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ l in atTop, ∀ a T : ℝ, startTime l≤a → a≤T → T≤upperTime n l →
      (∫ t in a..T, normalized x (2^l) (betaAt n) t) ≤ 5*threshold n l+C*T := by
  obtain ⟨C,c,m⟩ := heightMeanBound n
  refine ⟨C,c,?_⟩
  filter_upwards [d] with l e
  intro a T ha hT u
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  obtain ⟨w,r⟩ := normalizedBasic x h
  let f := normalized x (2^l) (betaAt n)
  obtain ⟨y,z⟩ := e (heightWord n (2^l))
  rw [normalizedEarly x h] at y
  have v := z (max 1 T) (le_max_left _ _) (max_le
    (le_add_of_nonneg_right (by unfold upperTime;positivity)) (by linarith))
  rw [normalizedLong] at v
  apply (intervalIntegral.integral_mono_interval ha hT (le_max_right 1 T) (f:=f)
    (ae_of_all _ (fun t => (r t).le)) (w.intervalIntegrable _ _)).trans
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (w.intervalIntegrable (μ:=volume) (startTime l) 1) (w.intervalIntegrable _ _)]
  have t : 0≤T := (earlyTimes n l).1.trans (ha.trans hT)
  have s : max 1 T-1 ≤ T := sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
  have j := (mul_le_mul_of_nonneg_left (m _ h) (sub_nonneg.mpr (le_max_left 1 T))).trans
    (mul_le_mul_of_nonneg_right s c.le)
  linarith only [y,(abs_le.mp v).2,j]

#print axioms heightMeanBound
#print axioms normalizedEscape
end BoxCount
