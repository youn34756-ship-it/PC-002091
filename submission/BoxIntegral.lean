import PeriodicWindow
import CubeImports

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Ratios (n : ℕ) := Fin n → ℝ

def ratioLaw (A : ℝ) (n : ℕ) : Measure (Ratios n) :=
  Measure.pi (fun _ => volume.restrict (Set.Ioc (0:ℝ) A))

def ratioBox (A : ℝ) (n : ℕ) : Set (Ratios n) :=
  Set.univ.pi (fun _ => Set.Ioc (0:ℝ) A)

theorem law_restrict (A : ℝ) (n : ℕ) :
    ratioLaw A n = volume.restrict (ratioBox A n) :=
  (Measure.restrict_pi_pi (fun _ => volume) (fun _ => Set.Ioc (0:ℝ) A)).symm

instance (A : ℝ) (n : ℕ) : IsFiniteMeasure (ratioLaw A n) := by
  unfold ratioLaw;infer_instance

variable {n : ℕ} {A : ℝ}

theorem boxMass (h : 0≤A) (n : ℕ) : (ratioLaw A n).real Set.univ=A^n := by
  simp [measureReal_def,ratioLaw,Measure.pi_univ,Real.volume_Ioc,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h]

theorem lawInt {F : Ratios n → ℝ} (c : Continuous F) (A : ℝ) :
    Integrable F (ratioLaw A n) := by
  rw [law_restrict]
  have e : ratioBox A n ⊆ Set.Icc (0:Ratios n) (fun _ => A) :=
    fun _ h => ⟨fun i => (h i trivial).1.le,fun i => (h i trivial).2⟩
  exact c.integrableOn_Icc.mono_set e

theorem pairInt {F : ℝ × Ratios n → ℝ} (c : Continuous F) (A a b : ℝ) :
    Integrable F ((volume.restrict (Set.Ioc a b)).prod (ratioLaw A n)) := by
  rw [law_restrict,Measure.prod_restrict]
  have e : Set.Ioc a b ×ˢ ratioBox A n ⊆
      Set.Icc a b ×ˢ Set.Icc (0:Ratios n) (fun _ => A) :=
    fun _ h => ⟨Set.Ioc_subset_Icc_self h.1,fun i => (h.2 i trivial).1.le,fun i => (h.2 i trivial).2⟩
  exact (c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set e

theorem boxSwap {a b : ℝ} (h : a≤b) (F : ℝ → Ratios n → ℝ)
    (c : Continuous (Function.uncurry F)) :
    (∫ x, ∫ t in a..b, F t x ∂volume ∂ratioLaw A n) =
    (∫ t in a..b, ∫ x, F t x ∂ratioLaw A n) := by
  simp only [intervalIntegral.integral_of_le h]
  exact (integral_integral_swap (f:=F) (pairInt c A a b)).symm

def pushRatio (p : ℝ × Ratios n) : Ratios (n+1) := Fin.cons p.1 p.2

theorem continuousPush : Continuous (pushRatio (n:=n)) := by
  apply continuous_pi
  intro i;cases i using Fin.cases
  · simpa only [pushRatio,Fin.cons_zero] using
      (continuous_fst : Continuous (Prod.fst : ℝ × Ratios n → ℝ))
  · next i =>
      simp only [pushRatio,Fin.cons_succ]
      exact (continuous_apply i).comp continuous_snd

theorem headIntegral (hA : 0≤A) {F : Ratios (n+1) → ℝ} (c : Continuous F) :
    (∫ x, F x ∂ratioLaw A (n+1)) =
      (∫ y, ∫ r in (0:ℝ)..A, F (pushRatio (r,y)) ∂volume ∂ratioLaw A n) := by
  have e := measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+1) => ℝ)
    (fun _ => volume.restrict (Set.Ioc (0:ℝ) A)) 0
  have q := (MeasurePreserving.symm _ e).integral_comp' F
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero] at q
  simp only [intervalIntegral.integral_of_le hA]
  apply q.symm.trans
  exact integral_prod_symm (fun z => F (pushRatio z)) (pairInt (c.comp continuousPush) A 0 A)

#print axioms law_restrict
#print axioms boxMass
#print axioms lawInt
#print axioms pairInt
#print axioms boxSwap
#print axioms continuousPush
#print axioms headIntegral
end BoxCount
