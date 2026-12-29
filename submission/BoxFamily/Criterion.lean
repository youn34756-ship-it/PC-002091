import BoxFamily.Together
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

def rationalTest (r : Ratios (n+1)) : Prop :=
  ∃ bits : ℕ → Bool, ∀ s : ℕ, ∀ i, ∃ p : ℤ,
    (p:ℝ) = radix (n+1)^s * orbit n bits s i ∧
    |radix (n+1)^s * r i - p| ≤ 1

theorem pass (n : ℕ) (bits : ℕ → Bool) : rationalTest (exampleRatios n bits) := by
  refine ⟨bits,?_⟩
  intro s i
  obtain ⟨a,e⟩ := integerCenters n bits s i
  refine ⟨a,e,?_⟩
  have p : 0 < radix (n+1) := by linarith [radix_big (n+1)]
  have h := encloses (follows n bits) i s
  unfold rad at h
  rw [e,←mul_sub,abs_mul,abs_of_pos (pow_pos p s),mul_comm]
  exact (le_div_iff₀ (pow_pos p s)).mp h

theorem identify {r : Ratios (n+1)} (t : rationalTest r) :
    ∃ bits : ℕ → Bool, r = exampleRatios n bits := by
  obtain ⟨bits,f⟩ := t
  refine ⟨bits,?_⟩
  funext i
  by_contra h
  have e : 0 < |r i-exampleRatios n bits i| := abs_pos.mpr (sub_ne_zero.mpr h)
  have l : 1 < radix (n+1) := by linarith [radix_big (n+1)]
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (2/|r i-exampleRatios n bits i|) l
  have u := (div_lt_iff₀ e).mp hs
  obtain ⟨a,ha,b⟩ := f s i
  have p : 0 < radix (n+1) ^ s := pow_pos (by linarith) s
  rw [ha,←mul_sub,abs_mul,abs_of_pos p] at b
  have v := encloses (follows n bits) i s
  unfold rad at v
  have w := (le_div_iff₀ p).mp v
  change |exampleRatios n bits i-orbit n bits s i| * _ ≤ _ at w
  rw [abs_sub_comm] at w
  have y := mul_le_mul_of_nonneg_left (abs_sub_le (r i) (orbit n bits s i) (exampleRatios n bits i)) p.le
  linarith

theorem answer {r : Ratios (n+1)} (hn : 2 ≤ n) (t : rationalTest r) :
    (∀ i, 0 < r i) ∧
    (∀ i, ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (16 * radix (n+1) * (q:ℝ)^2) ≤ |r i - (p:ℝ)/q|) ∧
    simultaneous r ∧ arithmeticCondition r ∧
    ∀ b : ℝ, 0 < b → boxResult (fun i => r i * b) b := by
  obtain ⟨bits,rfl⟩ := identify t
  obtain ⟨p,h,g⟩ := explicitResult hn bits
  exact ⟨p,h,joint (Nat.succ_pos _) (follows n bits),g⟩

def canonical (n : ℕ) := exampleRatios n (fun _ => false)

theorem oneExample (hn : 2 ≤ n) :
    rationalTest (canonical n) ∧ simultaneous (canonical n) ∧ arithmeticCondition (canonical n) ∧
    ∀ b : ℝ, 0 < b → boxResult (fun i => canonical n i * b) b :=
  ⟨pass n _,(answer hn (pass n (fun _ => false))).2.2⟩

theorem family (hn : 2 ≤ n) :
    Function.Injective (exampleRatios n) ∧
    ∀ bits : ℕ → Bool, let r := exampleRatios n bits
      rationalTest r ∧ simultaneous r ∧ arithmeticCondition r ∧
      ∀ b : ℝ, 0 < b → boxResult (fun i => r i * b) b :=
  ⟨distinct n,fun bits => ⟨pass n bits,(answer hn (pass n bits)).2.2⟩⟩

/-- Nearest-integer checks replace the quantifiers over all integer numerators. -/
theorem closest {q : ℕ} (hq : 0<q) (x : ℝ) (p : ℤ) :
    |x - (round (x*q) : ℝ)/q| ≤ |x - (p:ℝ)/q| := by
  have e : (0:ℝ)<q := by exact_mod_cast hq
  rw [←mul_le_mul_iff_left₀ (abs_pos.mpr e.ne'),←abs_mul,←abs_mul,
    sub_mul,sub_mul,div_mul_cancel₀ _ e.ne',div_mul_cancel₀ _ e.ne']
  exact round_le _ _

theorem clearFinite {D s : ℕ} (x : ℝ) :
    clear D s x ↔
    ∀ q ∈ range (rBase D^s+1), 0 < q → 4*(q:ℝ)^2 ≤ radix D^s →
      rad D s / 2 ≤ |x - (round (x*q):ℝ)/q| := by
  constructor
  · exact fun h q _ hq c => h q hq c _
  intro h q hq c a
  have y : (q:ℝ) ≤ (rBase D:ℝ)^s := by
    rw [radix_cast]
    nlinarith [show 1 ≤ (q:ℝ) by exact_mod_cast hq]
  have z : q ≤ rBase D^s := by exact_mod_cast y
  exact (h q (mem_range.mpr (Nat.lt_succ_of_le z)) hq c).trans (closest hq x a)

theorem freeFinite {D s : ℕ} (x : Ratios D) (b : Fin D → Bool) :
    free s x b ↔
    ∀ q ∈ range (size D s^D+1), 0 < q → 2*(D+1)*q ≤ size D s^D →
      ∃ i, rad D s / 8 ≤ |shift s x b i - (round (shift s x b i*q):ℝ)/q| := by
  constructor
  · intro h q _ hq c
    obtain ⟨i,e⟩ := h q hq c (fun i => round (shift s x b i*q))
    exact ⟨i,by rw [abs_sub_comm];exact e⟩
  intro h q hq c a
  have z : q ≤ size D s^D := (Nat.le_mul_of_pos_left q (by positivity : 0<2*(D+1))).trans c
  obtain ⟨i,e⟩ := h q (mem_range.mpr (Nat.lt_succ_of_le z)) hq c
  refine ⟨i,?_⟩
  rw [abs_sub_comm]
  exact e.trans (closest hq _ _)

#check answer
#check family
#print simultaneous
#check oneExample
#print axioms pass
#print axioms identify
#print axioms answer
#print axioms oneExample
#print axioms family
#print axioms closest
#print axioms clearFinite
#print axioms freeFinite
end PCBoxes
