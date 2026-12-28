import LowFrequencies
import SchwartzImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def delta {E F : Type} [Add E] [Sub F] (u : E) (f : E → F) : ℕ → E → F
  | 0,x => f x
  | k+1,x => delta u f k (x+u)-delta u f k x

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem deltaD (u : E) (f : SchwartzMap E F) (k : ℕ) (x : E) :
    HasFDerivAt (delta u f k) (delta u (SchwartzMap.fderivCLM ℝ E F f) k x) x := by
  induction k generalizing x with
  | zero => exact f.hasFDerivAt _
  | succ k ih =>
    have e : HasFDerivAt (fun y => y+u) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const u
    have v := (ih (x+u)).comp x e
    exact v.sub (ih x)

theorem differenceBound (k : ℕ) (f : SchwartzMap E F) :
    ∃ C : ℝ, 0<C ∧ ∀ u x, ‖delta u f k x‖≤C*‖u‖^k := by
  induction k generalizing F with
  | zero =>
    refine ⟨SchwartzMap.seminorm ℝ 0 0 f+1,
      add_pos_of_nonneg_of_pos (apply_nonneg _ _) (by norm_num),?_⟩
    intro u x
    rw [delta,pow_zero,mul_one]
    linarith [SchwartzMap.norm_le_seminorm ℝ f x]
  | succ k ih =>
    obtain ⟨C,c,h⟩ := ih (SchwartzMap.fderivCLM ℝ E F f)
    refine ⟨C,c,?_⟩
    intro u x
    have w (y : E) (_ : y∈Set.univ) : ‖fderiv ℝ (delta u f k) y‖≤C*‖u‖^k := by
      rw [(deltaD u f k y).fderiv]
      exact h u y
    have e := (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (deltaD u f k y).differentiableAt) w (Set.mem_univ x) (Set.mem_univ (x+u))
    rw [add_sub_cancel_left,mul_assoc,←pow_succ] at e
    exact e

theorem schwartzDecay (f : SchwartzMap E F) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x, ‖f x‖*‖x‖^k≤C := by
  refine ⟨SchwartzMap.seminorm ℝ k 0 f+1,
    add_pos_of_nonneg_of_pos (apply_nonneg _ _) (by norm_num),?_⟩
  intro x
  have e := SchwartzMap.le_seminorm ℝ k 0 f x
  rw [norm_iteratedFDeriv_zero] at e
  linarith

#print axioms deltaD
#print axioms differenceBound
#print axioms schwartzDecay
end BoxCount
