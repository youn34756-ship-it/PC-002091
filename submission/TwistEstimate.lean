import MixedCalculus

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem weightDecay (f : SchwartzMap E F) (a : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x, ‖f x‖*(1+‖x‖)^a ≤ C := by
  obtain ⟨A,p,w⟩ := schwartzDecay f 0
  obtain ⟨B,q,z⟩ := schwartzDecay f a
  refine ⟨2^a*(A+B),by positivity,?_⟩
  intro x
  have e := pow_mul_le_of_le_of_pow_mul_le (l:=a) (k:=0) (norm_nonneg x)
    (norm_nonneg (f x)) (C₁:=A) (C₂:=B) (by simpa using w x) (by simpa [mul_comm] using z x)
  rw [pow_zero,one_mul,Real.rpow_neg (by positivity),Real.rpow_natCast,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity)] at e
  exact e

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem twistEstimate (Q : QuadraticPhase E) (k a : ℕ) (f : SchwartzMap E F) :
    ∃ C : ℝ, 0<C ∧ ∀ s h : ℝ, 0<h → h≤1 → ∀ us : List E, us.length=k →
      (∀ u∈us, ‖u‖≤h) → ∀ x,
      ‖mixed us (twist Q s f) x‖ * (1+‖x‖)^a ≤ C*((1+‖rate s‖)*h)^k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,c,v⟩ := weightDecay f a
    refine ⟨C,c,?_⟩
    intro s h _ _ us l _ x
    rw [List.length_eq_zero_iff.mp l,mixed,twistNorm,pow_zero,mul_one]
    exact v x
  | succ k ih =>
    obtain ⟨A,p,w⟩ := ih (SchwartzMap.fderivCLM ℝ E F f)
    obtain ⟨B,q,z⟩ := ih (slopeWeight Q f)
    refine ⟨(A+B)*2^a,by positivity,?_⟩
    intro s h u v us l t x
    cases us with
    | nil => simp at l
    | cons y ys =>
      obtain ⟨e,r⟩ := List.forall_mem_cons.mp t
      have m := Nat.succ.inj l
      let R := ((1+‖rate s‖)*h)^k
      have j : 0<R := by unfold R;positivity
      rw [mixedShift]
      apply (gradientStep (fun b => mixedD (twistD Q s f) ys b) a
        (B:=(A+B)*(1+‖rate s‖)*R) ?_ x y (e.trans v)).trans
      · apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
        rw [pow_succ];unfold R;exact le_of_eq (by ring)
      intro b
      rw [mixedAdd]
      erw [mixedSmul ys (rate s) (twist Q s (slopeWeight Q f)) b]
      apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
      rw [norm_smul,add_mul,mul_assoc (‖rate s‖)]
      apply (add_le_add (w s h u v ys m r b)
        (mul_le_mul_of_nonneg_left (z s h u v ys m r b) (norm_nonneg _))).trans
      change A*R + ‖rate s‖*(B*R) ≤ _
      linarith only [mul_pos q j,mul_nonneg (mul_pos p j).le (norm_nonneg (rate s))]

#print axioms weightDecay
#print axioms twistEstimate
end BoxCount
