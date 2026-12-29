import BoxFamily.Limits
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

theorem alternative (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1)
    (v : Digit (n+1)) : ∃ a : Digit (n+1), a ≠ v ∧ score (s+1) (child s x a) < 1 := by
  let H := horizon (n+1)*(s+1)
  let T := (capacity (n+1):ℝ)
  have ht : 0<T := by unfold T;exact_mod_cast cap_pos (n+1)
  have z : (∑ a : Digit (n+1), T^(s+1) * mass (s+1) H (child s x a)) < T := by
    rw [←mul_sum]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mass_children s H x) (by positivity))
    rw [pow_succ',mul_assoc]
    exact (mul_lt_mul_of_pos_left g ht).trans_le (by rw [mul_one])
  by_contra! b
  have ub : (∑ a ∈ (univ.erase v), (3:ℝ)/4) ≤
      ∑ a : Digit (n+1), T^(s+1) * mass (s+1) H (child s x a) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset v univ) ?_)
    · apply sum_le_sum
      intro a ha
      have l := leak s (child s x a)
      unfold H T
      linarith [b a (mem_erase.mp ha).1]
    · intro a _ _
      have p : 0 ≤ mass (s+1) H (child s x a) := by
        unfold mass
        apply sum_nonneg
        intro t _
        unfold charge
        positivity
      positivity
  have c := digit_count n
  have d : 2 ≤ capacity (n+1) := by
    have w := wide (n+1)
    unfold capacity
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 2>0)
      (by exact Nat.mul_pos (by omega) (by omega) : 1 ≤ (width (n+1)-8)*(n+1))
  have v' := ub.trans_lt z
  rw [sum_const,card_erase_of_mem (mem_univ v),card_univ,nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card (Digit (n+1))),Nat.cast_one] at v'
  have u : 2*T ≤ Fintype.card (Digit (n+1)) := by unfold T;exact_mod_cast c
  have w : 2 ≤ T := by unfold T;exact_mod_cast d
  linarith

def options (s : ℕ) (x : Ratios (n+1)) :=
  (univ : Finset (Digit (n+1))).filter fun a => score (s+1) (child s x a) < 1

theorem available (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1) : (options s x).Nonempty := by
  obtain ⟨a,h⟩ := extend s x g
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩

@[instance_reducible] def lexD (D : ℕ) : LinearOrder (Digit D) := LinearOrder.lift' List.ofFn List.ofFn_injective

def selectDigit (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1) (bit : Bool) :=
  let _ := lexD (n+1)
  if bit then (options s x).max' (available s x g) else (options s x).min' (available s x g)

theorem validDigit (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1) (bit : Bool) :
    score (s+1) (child s x (selectDigit s x g bit)) < 1 := by
  let _ := lexD (n+1)
  have h : selectDigit s x g bit ∈ options s x := by
    unfold selectDigit
    split
    · exact max'_mem _ _
    · exact min'_mem _ _
  exact (mem_filter.mp h).2

theorem extremes {α : Type} [LinearOrder α] (S : Finset α) (h : S.Nonempty)
    (a : α) (ha : a ∈ S) (hne : a ≠ S.min' h) : S.max' h ≠ S.min' h := by
  intro eq
  exact hne (le_antisymm ((le_max' _ _ ha).trans eq.le) (min'_le _ _ ha))

theorem different (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1) :
    selectDigit s x g true ≠ selectDigit s x g false := by
  let _ := lexD (n+1)
  obtain ⟨a,h,j⟩ := alternative s x g (selectDigit s x g false)
  have hmem : a ∈ options s x := mem_filter.mpr ⟨mem_univ _,j⟩
  exact extremes (options s x) (available s x g) a hmem h

def run (n : ℕ) (bits : ℕ → Bool) : (s : ℕ) → { x : Ratios (n+1) // score s x < 1 }
  | 0 => ⟨fun _ => 2,initial _⟩
  | s+1 =>
    let u := run n bits s
    ⟨child s u.val (selectDigit s u.val u.property (bits s)), validDigit s u.val u.property (bits s)⟩

def orbit (n : ℕ) (bits : ℕ → Bool) (s : ℕ) := (run n bits s).val

theorem follows (n : ℕ) (bits : ℕ → Bool) : path (orbit n bits) := by
  refine ⟨rfl,fun s => ⟨selectDigit s _ (run n bits s).property (bits s), ?_⟩⟩
  unfold orbit
  rw [run]

def exampleRatios (n : ℕ) (bits : ℕ → Bool) := value (orbit n bits)

theorem explicitResult (hn : 2 ≤ n) (bits : ℕ → Bool) :
    let r := exampleRatios n bits
    (∀ i, 0 < r i) ∧
    (∀ i, ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (16 * radix (n+1) * (q:ℝ)^2) ≤ |r i - (p:ℝ)/q|) ∧
    arithmeticCondition r ∧
    ∀ b : ℝ, 0 < b → boxResult (fun i => r i * b) b := by
  let r := exampleRatios n bits
  have p := follows n bits
  have z : arithmeticCondition r := good_ratios p (fun s => (run n bits s).property)
  refine ⟨positive p,badly p,z,?_⟩
  intro b hb
  apply pc2091 hn (fun i => mul_pos (positive p i) hb) hb
  have e : ratios (fun i => r i*b) b = r := by
    funext i
    exact mul_div_cancel_right₀ _ hb.ne'
  change arithmeticCondition (ratios (fun i => r i*b) b)
  rw [e]
  exact z

#print axioms alternative
#print axioms available
#print axioms validDigit
#print axioms extremes
#print axioms different
#print axioms follows
#print axioms explicitResult
end PCBoxes
