import GridStability

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n l A : ℕ}

def inGrid (A k : ℕ) (p : Fin (n+1) → ℤ) : Prop :=
  ∀ i, 0 ≤ p i ∧ p i < (A:ℤ)*2^k

theorem gridInside {k : ℕ} {p : Fin (n+1) → ℤ} (g : inGrid A k p) :
    gridCell k p ⊆ ratioBox A (n+1) := by
  intro x h i _
  have u := h i trivial
  have a : (0:ℝ)≤p i := by exact_mod_cast (g i).1
  have b : (p i:ℝ)+1≤(A:ℝ)*2^k := by exact_mod_cast (show p i+1≤(A:ℤ)*2^k from (g i).2)
  exact ⟨lt_of_le_of_lt (div_nonneg a (by positivity)) u.1,
    u.2.trans ((div_le_iff₀ (by positivity)).mpr b)⟩

theorem gridForPoint {x : Ratios (n+1)} (g : ∀ i, 0≤x i ∧ x i<A) (k : ℕ) :
    inGrid A k (corner k x) := by
  intro i
  unfold corner
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg (g i).1 (by positivity)),Int.floor_lt.mpr ?_⟩
  push_cast
  exact mul_lt_mul_of_pos_right (g i).2 (by positivity)

abbrev Estimates (n : ℕ) := ℕ → (Fin (n+1) → ℤ) → ℚ

def threshold (n l : ℕ) := 2*scoreLevel n (2^l)

def accurate (A : ℕ) (f : Estimates n) :=
  ∀ᶠ l in atTop, let k := meshBlock (n+1)*l; ∀ p, inGrid A k p →
    |gridScore n l (gridPoint k p)-(f l p:ℝ)|≤1

def enumerates (A : ℕ) (f : Estimates n) (L : ℕ → List (Fin (n+1) → ℤ)) :=
  ∀ᶠ l in atTop, let k := meshBlock (n+1)*l; (L k).Nodup ∧
    ∀ p, p ∈ L k ↔ inGrid A k p ∧ (⌈threshold n l⌉:ℝ)≤(f l p:ℝ)

theorem markedInside (hn : 2≤n) {f : Estimates n} {L : ℕ → List (Fin (n+1) → ℤ)}
    (u : accurate A f) (v : enumerates A f L) :
    ∀ᶠ l in atTop, let k := meshBlock (n+1)*l; (L k).Nodup ∧
      ∀ p ∈ L k, gridCell k p ⊆ ratioBox A (n+1) ∩ badAt n l := by
  filter_upwards [u,v,gridStability n,levelLarge hn] with l a b d e
  refine ⟨b.1,?_⟩
  intro p hp x hx
  obtain ⟨g,r⟩ := (b.2 p).mp hp
  refine ⟨gridInside g hx,scoreBad.mp ?_⟩
  have j := (abs_le.mp (a p g)).1
  have q := (abs_le.mp (d _ _ (insideCell hx))).1
  have t := (Int.le_ceil _).trans r
  unfold threshold at t
  linarith only [j,q,t,e]

#print axioms gridInside
#print axioms gridForPoint
#print axioms markedInside
end BoxCount
