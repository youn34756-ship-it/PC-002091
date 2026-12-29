import PC2091
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000

def width (D : ℕ) := block D * (10*D+10)
def horizon (D : ℕ) := 2 * ((D+1)*width D + 4)
def capacity (D : ℕ) := 2^((width D - 8)*D)
def radix (D : ℕ) : ℝ := 2^width D
def spanN (D : ℕ) := 2^(width D-7)
variable {D n : ℕ}

theorem wide (D : ℕ) : 10 ≤ width D := by
  unfold width block
  nlinarith

theorem cap_pos (D : ℕ) : 0 < capacity D := by unfold capacity; positivity

theorem win (D : ℕ) : 4*horizon D*capacity D ≤ 2^horizon D := by
  let e := (D+1)*width D+4
  have h : horizon D=2*e := rfl
  have j : (width D-8)*D + 3 ≤ e := by
    unfold e
    nlinarith [Nat.mul_le_mul_right D (Nat.sub_le (width D) 8)]
  rw [h, two_mul e, pow_add]
  calc
    _ = e*2^((width D-8)*D+3) := by unfold capacity; rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) j)

theorem budget {k t : ℕ} (ht : horizon (n+1) ≤ t)
    (hk : width (n+1)*t ≤ k) (hu : k < width (n+1)*(t+1)) :
    width (n+1) + t + bitBudget (n+1) k + t ≤ ((width (n+1)-8)*(n+1))*t := by
  let D := n+1
  have hd : 0 < D := Nat.succ_pos n
  have hp : 0 < block D := by unfold block; omega
  have v : bitBudget D k + (10*D+10)*t ≤ D*k := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.add_mul]
    have a : bitBudget D k * block D ≤ (D*block D-1)*k := Nat.div_mul_le_self _ _
    change block D*(10*D+10)*t ≤ k at hk
    have i : 1 ≤ D * block D := Nat.mul_pos hd hp
    have b : (D*block D-1)*k + k = D*k*block D := by
      rw [←Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel i];ring
    nlinarith
  have c : width D + D * width D ≤ t := by
    change 2*((D+1)*width D+4) ≤ t at ht
    nlinarith
  have d : D*k ≤ D*(width D*(t+1)) := Nat.mul_le_mul_left D hu.le
  have e : width D - 8 + 8 = width D := Nat.sub_add_cancel (by have := wide D;omega)
  change width D + t + bitBudget D k + t ≤ ((width D-8)*D)*t
  nlinarith [congrArg (fun a => a*D*t) e]

def center {D : ℕ} (k : ℕ) (p : Fin D → ℤ) : Ratios D :=
  fun i => (p i : ℝ)/2^k

def points (n t : ℕ) : Finset (Ratios (n+1)) :=
  (range (width (n+1))).biUnion fun j =>
    (range (t+1)).biUnion fun A =>
      let k := width (n+1)*t+j
      (numeratorList n A k).toFinset.image (center k)

theorem packing (n t : ℕ) (ht : horizon (n+1) ≤ t) :
    (points n t).card * 2^t ≤ capacity (n+1)^t := by
  let b := width (n+1)
  let K := b*(t+1)-1
  have w : 10 ≤ b := wide _
  have u : b*t ≤ K := by unfold K; rw [Nat.mul_succ];omega
  have l : K < b*(t+1) := by unfold K;rw [Nat.mul_succ];omega
  have h : (points n t).card ≤ b*((t+1)*2^bitBudget (n+1) K) := by
    unfold points
    apply le_trans (card_biUnion_le_card_mul _ _ ((t+1)*2^bitBudget (n+1) K) ?_)
    · simp [b]
    intro j hj
    apply le_trans (card_biUnion_le_card_mul _ _ (2^bitBudget (n+1) K) ?_)
    · simp
    intro A _
    apply card_image_le.trans
    apply (List.toFinset_card_le _).trans
    apply (List.length_take_le _ _).trans
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    change b*t + j ≤ K
    have v : j < b := mem_range.mp hj
    unfold K
    rw [Nat.mul_succ]
    omega
  calc
    _ ≤ 2^b * (2^t * 2^bitBudget (n+1) K) * 2^t :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)))
    _ ≤ _ := by
      unfold capacity
      rw [←pow_add, ←pow_add, ←pow_add, ←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      simpa only [Nat.add_assoc] using budget ht u l

#print axioms wide
#print axioms cap_pos
#print axioms win
#print axioms budget
#print axioms packing
end PCBoxes
