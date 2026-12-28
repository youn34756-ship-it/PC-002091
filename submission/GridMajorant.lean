import FrequencySplit

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {d R k : ℕ} {M N δ : ℝ}


def damp (j : ℤ) : ℝ := 1/(|(j:ℝ)|+1)^2

def dampPair (z : ModePair) := damp z.1*damp z.2

def gridMajorant (z : Site d) := ∏ i, dampPair (z i)

theorem pairPositive (z : ModePair) : 0<dampPair z := by
  unfold dampPair damp;positivity

theorem gridPositive (z : Site d) : 0<gridMajorant z := prod_pos (fun _ _ => pairPositive _)

theorem dampSummable : Summable damp := by
  have e := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ)))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [damp] using e

theorem gridSummable (d : ℕ) : Summable (gridMajorant (d:=d)) := by
  induction d with
  | zero => exact summable_of_ne_finset_zero (s:=univ) (fun i hi => False.elim (hi (mem_univ i)))
  | succ d ih =>
    have h : 0≤damp := fun i => by change 0≤damp i;unfold damp;positivity
    have t : Summable dampPair := dampSummable.mul_of_nonneg dampSummable h h
    have q := t.mul_of_nonneg ih (fun i => (pairPositive i).le) (fun i => (gridPositive i).le)
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ModePair)).summable_iff.mp
    apply q.congr
    rintro ⟨z,x⟩
    change dampPair z*gridMajorant x=gridMajorant (Fin.cons z x)
    rw [gridMajorant,gridMajorant,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem gridLower {z : Site d} (p : 1≤‖liftSite z‖) :
    1≤gridMajorant z * (2*‖liftSite z‖)^(4*d) := by
  let T := 2*‖liftSite z‖
  have e (j : ℤ) (h : |(j:ℝ)|≤‖liftSite z‖) : 1≤damp j * T^2 := by
    rw [damp,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) (by unfold T;linarith) _
  have u (i : Fin d) : 1≤dampPair (z i)*T^4 := by
    have a := norm_le_pi_norm (liftSite z) i
    simp only [liftSite,Prod.norm_def,max_le_iff,Real.norm_eq_abs] at a
    apply (one_le_mul_of_one_le_of_one_le (e _ a.1) (e _ a.2)).trans
    unfold dampPair
    exact le_of_eq (by ring)
  rw [gridMajorant,pow_mul,←show ∏ _i : Fin d, T^4=((2*‖liftSite z‖)^4)^d by
    simp [T],←prod_mul_distrib]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun _ => (1:ℝ))
    (g:=fun i => dampPair (z i)*T^4) (fun _ _ => zero_le_one) (fun i _ => u i)

#print axioms pairPositive
#print axioms gridPositive
#print axioms dampSummable
#print axioms gridSummable
#print axioms gridLower
end BoxCount
