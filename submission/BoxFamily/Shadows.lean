import BoxFamily.BaseGeometry
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000

open scoped Classical
variable {D n : ℕ}

def shadow (s : ℕ) (x y : Ratios D) := ∀ i, |x i-y i| ≤ 2*rad D s

theorem shadow_up (s : ℕ) (x y : Ratios D) (a : Digit D)
    (h : shadow (s+1) (child s x a) y) : shadow s x y := by
  intro i
  have z := displacement s x a i
  rw [abs_sub_comm] at z
  linarith [h i,abs_sub_le (x i) (child s x a i) (y i),rad_step D s,rad_pos D (s+1)]

theorem shadow_unique (s : ℕ) (x y : Ratios D) (a b : Digit D)
    (u : shadow (s+1) (child s x a) y) (v : shadow (s+1) (child s x b) y) : a=b := by
  funext i
  apply Fin.ext
  have j : ∀ l m : Digit D, shadow (s+1) (child s x l) y →
      shadow (s+1) (child s x m) y → (l i).val ≤ (m i).val := by
    intro l m hl hm
    by_contra! g
    have t : ((m i).val:ℝ)+1 ≤ (l i).val := by exact_mod_cast g
    have o := (abs_le.mp (hl i)).2
    have p := (abs_le.mp (hm i)).1
    unfold child at o p
    nlinarith [mul_le_mul_of_nonneg_right t (rad_pos D (s+1)).le,rad_pos D (s+1)]
  exact le_antisymm (j a b u v) (j b a v u)

def active (s t : ℕ) (x : Ratios (n+1)) :=
  (points n t).filter fun y => horizon (n+1) ≤ t ∧ s ≤ t ∧ shadow s x y

theorem active_bound (s t : ℕ) (x : Ratios (n+1)) :
    (active s t x).card*2^t ≤ capacity (n+1)^t := by
  by_cases h : horizon (n+1) ≤ t
  · exact (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans (packing n t h)
  · simp [active,h]

theorem active_mem {s t : ℕ} {x y : Ratios (n+1)} :
    y ∈ active s t x ↔ y ∈ points n t ∧ horizon (n+1) ≤ t ∧ s ≤ t ∧ shadow s x y := by
  unfold active
  exact mem_filter

theorem packed {ι α : Type} [Fintype ι] (V : ι → Finset α) (W : Finset α)
    (dis : ∀ a b y, y ∈ V a → y ∈ V b → a=b)
    (sub : ∀ a y, y ∈ V a → y ∈ W) : ∑ i, (V i).card ≤ W.card := by
  have p : (↑(univ : Finset ι) : Set _).PairwiseDisjoint V := by
    intro a _ b _ nab
    exact Finset.disjoint_left.mpr fun {y} ha hb => nab (dis a b y ha hb)
  rw [←card_biUnion p]
  apply card_le_card
  intro y hy
  obtain ⟨a,_,h⟩ := mem_biUnion.mp hy
  exact sub a y h

attribute [local irreducible] active points spanN width child

theorem children_bound (s t : ℕ) (x : Ratios (n+1)) :
    ∑ a : Digit (n+1), (active (s+1) t (child s x a)).card ≤ (active s t x).card := by
  apply packed (fun a => active (s+1) t (child s x a)) (active s t x)
  · intro a b y ha hb
    exact shadow_unique s x y a b (active_mem.mp ha).2.2.2 (active_mem.mp hb).2.2.2
  · intro a y h
    have fa := active_mem.mp h
    exact active_mem.mpr ⟨fa.1,fa.2.1,le_trans (Nat.le_succ s) fa.2.2.1,shadow_up s x y a fa.2.2.2⟩

def charge (s t : ℕ) (x : Ratios (n+1)) : ℝ :=
  ((active s t x).card:ℝ) / (capacity (n+1):ℝ)^t

def mass (s L : ℕ) (x : Ratios (n+1)) : ℝ := ∑ t ∈ range L, charge s t x

def score (s : ℕ) (x : Ratios (n+1)) : ℝ :=
  (capacity (n+1):ℝ)^s * mass s (horizon (n+1)*(s+1)) x

theorem charge_bound (s t : ℕ) (x : Ratios (n+1)) : charge s t x ≤ 1/(2:ℝ)^t := by
  have h := cap_pos (n+1)
  unfold charge
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast active_bound s t x

theorem mass_children (s L : ℕ) (x : Ratios (n+1)) :
    ∑ a : Digit (n+1), mass (s+1) L (child s x a) ≤ mass s L x := by
  unfold mass charge
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast children_bound s t x

#print axioms shadow_up
#print axioms shadow_unique
#print axioms active_bound
#print axioms active_mem
#print axioms packed
#print axioms children_bound
#print axioms charge_bound
#print axioms mass_children
end PCBoxes
