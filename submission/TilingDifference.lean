import UnitTiling

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def shiftDiff {E F : Type} [Add E] [Sub F] (u : E) (f : E → F) :=
  fun x => f (x+u) - f x

def mixed {E F : Type} [Add E] [Sub F] : List E → (E → F) → E → F
  | [], f => f
  | u::us, f => mixed us (shiftDiff u f)

variable {E I : Type} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Countable I]


def samplesAt (g : Tiling E I) (f : E → ℂ) (u : E) :=
  fun i => f (g.lift i + u)

def discrete (g : Tiling E I) (f : E → ℂ) :=
  ∑' i, f (g.lift i)

theorem errorIdentity (g : Tiling E I) {f : E → ℂ} (h : Integrable f)
    (s : Summable (fun i => f (g.lift i))) :
    (∫ u in g.cell, discrete g (shiftDiff u f)) = (∫ x, f x) - discrete g f := by
  have v : volume g.cell ≠ ⊤ := by rw [g.unitVol];simp
  have c (i : I) : IntegrableOn (fun _ : E => f (g.lift i)) g.cell := integrableOn_const v
  let F := fun i u => shiftDiff u f (g.lift i)
  have a (i : I) : IntegrableOn (F i) g.cell :=
    (h.comp_add_left _).integrableOn.sub (c i)
  have b : Summable (fun i => ∫ u in g.cell, ‖F i u‖) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      _ ((tilingIntegral g h.norm).summable.add s.norm)
    intro i
    have e := integral_mono (a i).norm
      ((h.comp_add_left (g.lift i)).norm.integrableOn.add (c i).norm)
      (fun u => norm_sub_le (f (g.lift i+u)) (f (g.lift i)))
    simp only [Pi.add_apply] at e
    rw [integral_add (h.comp_add_left _).norm.integrableOn (c i).norm] at e
    simpa only [setIntegral_const,Measure.real,g.unitVol,ENNReal.toReal_one,one_smul] using e
  have w := integral_tsum_of_summable_integral_norm a b
  have j (i : I) : (∫ u in g.cell, F i u) =
      (∫ u in g.cell, f (g.lift i+u)) - f (g.lift i) := by
    unfold F shiftDiff
    rw [integral_sub (h.comp_add_left _).integrableOn (c i),setIntegral_const,
      Measure.real,g.unitVol,ENNReal.toReal_one,one_smul]
  simp_rw [j] at w
  exact w.symm.trans ((tilingIntegral g h).sub s.hasSum).tsum_eq

theorem discreteError (g : Tiling E I) {f : E → ℂ} (h : Integrable f)
    (s : ∀ v, Summable (samplesAt g f v)) (k : ℕ) (B : ℝ)
    (r : ∀ us : List E, us.length = k+1 → (∀ u∈us, ‖u‖≤1) → ‖discrete g (mixed us f)‖≤B) :
    ‖discrete g f - ∫ x, f x‖≤B := by
  have t : Summable (fun i => f (g.lift i)) := by
    have z := s 0;unfold samplesAt at z;simpa using z
  rw [norm_sub_rev,←errorIdentity g h t]
  suffices w : ∀ u∈g.cell, ‖discrete g (shiftDiff u f)‖≤B by
    have z := norm_setIntegral_le_of_norm_le_const (by rw [g.unitVol];simp) w
    rw [Measure.real,g.unitVol,ENNReal.toReal_one,mul_one] at z
    exact z
  induction k generalizing f with
  | zero =>
    intro u hu
    exact r [u] rfl (by simpa using g.small u hu)
  | succ k ih =>
    intro u hu
    have d : Integrable (shiftDiff u f) := (h.comp_add_right u).sub h
    have e : (∫ x, shiftDiff u f x) = 0 := by
      unfold shiftDiff
      rw [integral_sub (h.comp_add_right u) h,integral_add_right_eq_self,sub_self]
    have a (v : E) : Summable (samplesAt g (shiftDiff u f) v) := by
      unfold samplesAt shiftDiff
      simp only [add_assoc]
      exact (s (v+u)).sub (s v)
    have b : Summable (fun i => shiftDiff u f (g.lift i)) := by
      have z := a 0;unfold samplesAt at z;simpa using z
    have j := ih d a (fun us l p => r (u::us) (by simp [l]) (by rw [List.forall_mem_cons];exact ⟨g.small u hu,p⟩)) b
    have z := norm_setIntegral_le_of_norm_le_const (by rw [g.unitVol];simp) j
    rw [errorIdentity g d b,e,zero_sub,norm_neg,Measure.real,g.unitVol,ENNReal.toReal_one,mul_one] at z
    exact z

#print axioms errorIdentity
#print axioms discreteError
end BoxCount
