import BoxFamily.Sides
open BoxCount Finset Filter
noncomputable section
namespace PCBoxes
set_option maxHeartbeats 800000

variable {D : ℕ}

def child (s : ℕ) (x : Ratios D) (a : Digit D) : Ratios D :=
  fun i => target s x i + 8*((a i).val:ℝ)*rad D (s+1)

theorem closeTarget (s : ℕ) (x : Ratios D) (a : Digit D) (i : Fin D) :
    |child s x a i-target s x i| ≤ rad D s/16 := by
  have e : ((a i).val:ℝ) < spanN D := by exact_mod_cast (a i).isLt
  have h : 0 < radix D := by linarith [radix_big D]
  unfold child
  rw [add_sub_cancel_left,abs_of_nonneg (by have := rad_pos D (s+1); positivity)]
  unfold rad
  rw [pow_succ]
  field_simp
  all_goals nlinarith [radix_eq D,show (0:ℝ)≤spanN D by positivity]

theorem pad (s : ℕ) (x : Ratios D) (a : Digit D) (i : Fin D) :
    |child s x a i-anchor s x i| ≤ 3*rad D s/16 := by
  have e : |target s x i-anchor s x i| ≤ rad D s/8 := by
    unfold target shift
    rw [add_sub_cancel_left]
    split <;> rw [abs_le] <;> constructor <;> linarith [rad_pos D s]
  linarith [closeTarget s x a i,abs_sub_le (child s x a i) (target s x i) (anchor s x i)]

theorem displacement (s : ℕ) (x : Ratios D) (a : Digit D) (i : Fin D) :
    |child s x a i-x i| ≤ 3*rad D s/4 := by
  have u := pad s x a i
  have v := abs_sub_le (child s x a i) (anchor s x i) (x i)
  have w : |anchor s x i-x i| ≤ rad D s/2 := by
    unfold anchor
    split <;> rw [abs_le] <;> constructor <;> linarith [rad_pos D s]
  linarith [rad_pos D s]

#print axioms closeTarget
#print axioms pad
#print axioms displacement
end PCBoxes
