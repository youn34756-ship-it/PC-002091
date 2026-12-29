import BoxFamily.Addresses
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000
attribute [local irreducible] active points spanN width child
open scoped Classical
variable {n : ℕ}

variable {D : ℕ} {X : ℕ → Ratios D}

theorem chosenGap (p : path X) (s q : ℕ) (hq : 0<q)
    (cap : 2*(D+1)*q ≤ size D s^D) (a : Fin D → ℤ) :
    ∃ i, rad D s / 32 ≤ |value X i - (a i:ℝ)/q| := by
  obtain ⟨i,h⟩ := faceFree s (anchor s (X s)) q hq cap a
  change rad D s/8 ≤ |(a i:ℝ)/q-target s (X s) i| at h
  obtain ⟨v,j⟩ := p.2 s
  have u := encloses p i (s+1)
  rw [j] at u
  refine ⟨i,?_⟩
  have l := abs_sub_le (value X i) (child s (X s) v i) (target s (X s) i)
  have e := abs_sub_le ((a i:ℝ)/q) (value X i) (target s (X s) i)
  rw [abs_sub_comm ((a i:ℝ)/q) (value X i)] at e
  linarith [rad_step D s,rad_pos D (s+1),closeTarget s (X s) v i]

theorem size_geometric (D s : ℕ) : size D s ^ D = (2^(10*block D*D))^s := by
  unfold size
  rw [←pow_mul,←pow_mul]
  congr 1
  ring

def simultaneous (r : Ratios D) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ a : Fin D → ℤ, ∃ i,
    1 ≤ (32 * radix D * |r i - (a i:ℝ)/q|)^D * (2 * ((D:ℝ)+1) * q)^(D+1)

theorem joint (hD : 0 < D) (p : path X) : simultaneous (value X) := by
  intro q hq a
  let P := 2^(10*block D*D)
  have ep : 1 < P := by
    have u : 0 < block D := by unfold block; omega
    exact Nat.one_lt_pow (by positivity) (by decide)
  let Q := 2*(D+1)*q
  have hp : 1 ≤ Q := by change 0 < Q; unfold Q; positivity
  obtain ⟨s,lo,hi⟩ := exists_nat_pow_near hp ep
  change (2^(10*block D*D))^s ≤ Q at lo
  change Q < (2^(10*block D*D))^(s+1) at hi
  rw [←size_geometric] at lo hi
  obtain ⟨i,j⟩ := chosenGap p (s+1) q hq hi.le a
  refine ⟨i,?_⟩
  let z := |value X i - (a i:ℝ)/q|
  have rz : 0 < radix D := by linarith [radix_big D]
  have e : 1 ≤ 32 * radix D * z * (size D s:ℝ)^(D+1) := by
    rw [size_eq]
    change 1 / radix D ^ (s+1) / 32 ≤ z at j
    rw [pow_succ] at j
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)] at j
    linarith
  have u : 1 ≤ (32 * radix D * z * (size D s:ℝ)^(D+1))^D := one_le_pow₀ e
  rw [mul_pow,←pow_mul,Nat.mul_comm (D+1),pow_mul] at u
  have k : (size D s:ℝ)^D ≤ 2 * ((D:ℝ)+1) * q := by unfold Q at lo;exact_mod_cast lo
  have g : 0 ≤ z := abs_nonneg _
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (by positivity) k _

#print axioms chosenGap
#print axioms size_geometric
#print axioms joint
end PCBoxes
