import AllTestPrimitives

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def axis (R : ℕ) := Icc (-(R:ℤ)) (R:ℤ)
def width (R : ℕ) := 2*R+1

theorem axisSize (R : ℕ) : (axis R).card=width R := by
  rw [axis,Int.card_Icc,width]
  omega

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_int (k : ℤ) : phase k=1 := by
  rw [phase,Complex.ofReal_intCast,mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem phase_unit {x : ℝ} (h : phase x=1) : ∃ k : ℤ, x=k := by
  obtain ⟨k,e⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast]
  apply mul_left_cancel₀ (show (2:ℂ)*Real.pi*Complex.I ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  exact e.trans (mul_comm _ _)

theorem axisSum (R : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ axis R, f j = ∑ k ∈ range (width R), f (k-R) := by
  symm
  refine sum_bij' (fun k _ => (k:ℤ)-R) (fun j _ => (j+R).toNat) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [axis,mem_Icc,width,mem_range];intros;omega

theorem charCancel {R : ℕ} {a b : ℤ} (u : a∈axis R) (v : b∈axis R) (w : a≠b) :
    phase (((a:ℝ)-b)/width R) ≠ 1 := by
  intro e
  obtain ⟨k,h⟩ := phase_unit e
  rw [axis,mem_Icc] at u v
  have p : 0<(width R:ℝ) := by unfold width;positivity
  have y : ((a:ℝ)-b) = k*(width R:ℝ) := (div_eq_iff p.ne').mp h
  have l : -(width R:ℤ)<a-b := by unfold width;omega
  have r : a-b<(width R:ℤ) := by unfold width;omega
  have q : (-1:ℝ)<k := by
    apply (mul_lt_mul_iff_left₀ p).mp
    rw [←y,neg_one_mul]
    exact_mod_cast l
  have t : (k:ℝ)<1 := by
    apply (mul_lt_mul_iff_left₀ p).mp
    rw [←y,one_mul]
    exact_mod_cast r
  have z : k=0 := by
    have : (-1:ℤ)<k := by exact_mod_cast q
    have : k<(1:ℤ) := by exact_mod_cast t
    omega
  rw [z,Int.cast_zero,zero_mul] at y
  exact w (by exact_mod_cast sub_eq_zero.mp y)

theorem axisOrtho {R : ℕ} {a b : ℤ} (u : a∈axis R) (v : b∈axis R) :
    ∑ j ∈ axis R, phase (j*(((a:ℝ)-b)/width R)) =
      if a=b then (width R:ℂ) else 0 := by
  by_cases w : a=b
  · subst b;simp [phase_zero,axisSize]
  rw [ite_eq_right w,axisSum]
  let s := ((a:ℝ)-b)/width R
  let f (i : ℕ) := phase (((i:ℤ)-R:ℤ)*s)
  have t (i : ℕ) : f i*(phase s-1)=f (i+1)-f i := by
    unfold f
    rw [mul_sub,mul_one,←phase_add]
    push_cast
    congr 2;ring
  have e : f (width R) = f 0 := by
    have p : (width R:ℝ)≠0 := by unfold width;positivity
    have j : (width R:ℝ)*s=↑(a-b:ℤ) := by unfold s;push_cast;field_simp
    unfold f
    push_cast
    rw [sub_mul,j,sub_eq_add_neg,phase_add,phase_int,one_mul,zero_sub,neg_mul]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (charCancel u v w))
  change (∑ i ∈ range (width R), f i)*(phase s-1)=0*_
  rw [sum_mul,zero_mul]
  simp only [t,sum_range_sub,e,sub_self]

#print axioms axisSize
#print axioms phase_zero
#print axioms phase_int
#print axioms phase_unit
#print axioms axisSum
#print axioms charCancel
#print axioms axisOrtho
end BoxCount
