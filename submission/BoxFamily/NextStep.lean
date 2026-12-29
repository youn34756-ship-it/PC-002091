import BoxFamily.Shadows
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

theorem leak (s : ℕ) (x : Ratios (n+1)) :
    score (s+1) x ≤ (capacity (n+1):ℝ)^(s+1)*mass (s+1) (horizon (n+1)*(s+1)) x + 1/4 := by
  let H := horizon (n+1)
  let T := capacity (n+1)
  have hH : 0 < H := by unfold H horizon;positivity
  have hT : 0 < T := cap_pos _
  let L := H*(s+1)
  have q : 4*H*T^(s+1) ≤ 2^L := by
    unfold L
    rw [pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (win (n+1)) (s+1))
    rw [mul_pow]
    apply Nat.mul_le_mul_right
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<4*H) (by omega : 1≤s+1)
  have e : (∑ j ∈ range H, charge (s+1) (L+j) x) ≤ (H:ℝ)*(1/2^L) := by
    apply le_trans (sum_le_card_nsmul _ _ (1/(2:ℝ)^L) ?_)
    · simp
    intro j _
    exact (charge_bound _ _ _).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have r : (T:ℝ)^(s+1)*((H:ℝ)*(1/2^L)) ≤ 1/4 := by
    have z : (4:ℝ)*H*T^(s+1) ≤ 2^L := by exact_mod_cast q
    field_simp
    linarith
  have y := (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (T:ℝ)^(s+1))).trans r
  unfold score mass
  rw [Nat.mul_succ (horizon (n+1)) (s+1),sum_range_add,mul_add]
  exact add_le_add le_rfl y

theorem digit_count (n : ℕ) : 2 * capacity (n+1) ≤ Fintype.card (Digit (n+1)) := by
  unfold Digit
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  unfold capacity spanN
  rw [←pow_mul,←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have h : width (n+1) - 7 = width (n+1) - 8 + 1 := by have := wide (n+1);omega
  rw [h,Nat.add_mul,one_mul]
  omega

theorem initial (x : Ratios (n+1)) : score 0 x < 1 := by
  have j : mass 0 (horizon (n+1)) x = 0 := by
    apply sum_eq_zero
    intro t ht
    have h : active 0 t x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact Nat.not_le.mpr (mem_range.mp ht) (active_mem.mp hy).2.1
    simp [charge,h]
  simp [score,j]

theorem extend (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1) :
    ∃ a : Digit (n+1), score (s+1) (child s x a) < 1 := by
  let H := horizon (n+1)*(s+1)
  let T := (capacity (n+1):ℝ)
  have ht : 0<T := by unfold T;exact_mod_cast cap_pos (n+1)
  have z : (∑ a : Digit (n+1), T^(s+1) * mass (s+1) H (child s x a)) < T := by
    rw [←mul_sum]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mass_children s H x) (by positivity))
    rw [pow_succ',mul_assoc]
    exact (mul_lt_mul_of_pos_left g ht).trans_le (by rw [mul_one])
  by_contra! b
  have ub : (∑ _a : Digit (n+1), (1:ℝ)/2) ≤
      ∑ a : Digit (n+1), T^(s+1) * mass (s+1) H (child s x a) := by
    apply sum_le_sum
    intro a _
    have l := leak s (child s x a)
    unfold H T
    linarith [b a]
  have v := ub.trans_lt z
  rw [sum_const,card_univ,nsmul_eq_mul] at v
  have u : 2*T ≤ Fintype.card (Digit (n+1)) := by unfold T;exact_mod_cast digit_count n
  linarith

theorem exclusion (s : ℕ) (x : Ratios (n+1)) (g : score s x < 1)
    (h : horizon (n+1) ≤ s) (y : Ratios (n+1)) (hy : y ∈ points n s) :
    ¬shadow s x y := by
  intro z
  have t : y ∈ active s s x := active_mem.mpr ⟨hy,h,le_rfl,z⟩
  have a := card_pos.mpr (show (active s s x).Nonempty from ⟨y,t⟩)
  have p : 0 < horizon (n+1) := by unfold horizon;positivity
  have l : s ∈ range (horizon (n+1)*(s+1)) := by
    rw [mem_range]; nlinarith
  have e : charge s s x ≤ mass s (horizon (n+1)*(s+1)) x :=
    single_le_sum (f:=fun j => charge s j x) (fun j _ => by unfold charge;positivity) l
  have c := cap_pos (n+1)
  have v := (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (capacity (n+1):ℝ)^s)).trans_lt g
  unfold charge at v
  rw [mul_div_cancel₀ _ (by positivity)] at v
  exact Nat.not_lt.mpr a (by exact_mod_cast v)

#print axioms leak
#print axioms digit_count
#print axioms initial
#print axioms extend
#print axioms exclusion
end PCBoxes
