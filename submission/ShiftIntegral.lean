import ProductDifference

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

open scoped ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


def cross (f : SchwartzMap E ℂ) (v x : E) := f (x+v) * conj (f x)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem deltaCrossCont (f : SchwartzMap E ℂ) (h v : E) (k : ℕ) :
    Continuous (delta h (cross f v) k) := by
  induction k with
  | zero =>
    exact (f.continuous.comp (continuous_id.add continuous_const)).mul f.continuous.star
  | succ k ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih

theorem deltaCrossBound (f : SchwartzMap E ℂ) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ h : E, ‖h‖≤1 → ∀ v : E, ∀ g : E → ℂ,
      Continuous g → (∀ x, ‖g x‖=1) →
      Integrable (fun x => delta h (cross f v) k x*g x) ∧
      ‖∫ x, delta h (cross f v) k x*g x‖ ≤ C*‖h‖^k := by
  obtain ⟨A,p,w⟩ := productDelta f k (decayOrder E) 0 0
  let Z := ∫ x : E, envelope x
  have z : 0≤Z := integral_nonneg fun x => by unfold envelope;positivity
  refine ⟨1+A*Z,by positivity,?_⟩
  intro h u v g c e
  have t (x : E) : ‖delta h (cross f v) k x*g x‖ ≤ A*‖h‖^k*envelope x := by
    rw [norm_mul,e,mul_one,envelope,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact w h u v x
  have i := (envelopeInt (E:=E)).const_mul (A*‖h‖^k)
  have j : Integrable (fun x => delta h (cross f v) k x*g x) :=
    i.mono' ((deltaCrossCont f h v k).mul c).aestronglyMeasurable (Eventually.of_forall t)
  refine ⟨j, (norm_integral_le_integral_norm _).trans ((integral_mono j.norm i t).trans ?_)⟩
  rw [integral_const_mul]
  change A*‖h‖^k*Z ≤ _
  linarith only [pow_nonneg (norm_nonneg h) k]

theorem flipIntegral (f : SchwartzMap E ℂ) (h v : E) (u : ‖h‖≤1) (g : E → ℂ)
    (c : Continuous g) (e : ∀ x, ‖g x‖=1) (r : ∀ x, g (x+h) = -g x) (k : ℕ) :
    (∫ x, delta h (cross f v) k x*g x) = (-2:ℂ)^k * ∫ x, cross f v x*g x := by
  induction k with
  | zero => rw [pow_zero,one_mul];rfl
  | succ k ih =>
    obtain ⟨_,_,a⟩ := deltaCrossBound f k
    let F := fun x => delta h (cross f v) k x*g x
    have i : Integrable F := (a h u v g c e).1
    have b (x : E) : delta h (cross f v) (k+1) x*g x = -F (x+h) - F x := by
      rw [delta,sub_mul]
      simp [F,r]
    simp_rw [b]
    rw [integral_sub (f:=fun t => -F (t+h)) (i.comp_add_right h).neg i,integral_neg,integral_add_right_eq_self]
    unfold F
    rw [ih,pow_succ];ring

#print axioms deltaCrossCont
#print axioms deltaCrossBound
#print axioms flipIntegral
end BoxCount
