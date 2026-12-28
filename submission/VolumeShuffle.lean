import PairRotation

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {A B C : Type} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C]
  [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)] [SigmaFinite (volume : Measure C)]

theorem swapVolume : MeasurePreserving (Prod.swap : A × B → B × A) := Measure.measurePreserving_swap

omit [SigmaFinite (volume : Measure A)] in
theorem reassociateVolume : MeasurePreserving (fun x : (A × B) × C => (x.1.1,x.1.2,x.2)) :=
  measurePreserving_prodAssoc volume volume volume

omit [SigmaFinite (volume : Measure A)] in
theorem groupVolume : MeasurePreserving (fun x : A × B × C => ((x.1,x.2.1),x.2.2)) :=
  (measurePreserving_prodAssoc volume volume volume).symm

theorem pairVolume : MeasurePreserving (fun x : (A × B) × C => ((x.1.1,x.2),x.1.2)) :=
  (groupVolume (A:=A) (B:=C) (C:=B)).comp
    (((MeasurePreserving.id volume).prod swapVolume).comp reassociateVolume)

theorem putVolume {n : ℕ} : MeasurePreserving (fun x : Duo × Space n =>
    (Fin.cons x.1 x.2 : Space (n+1))) := by
  have h := (measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+1) => Duo)
    (fun _ => volume) 0).symm
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_zero] at h
  exact h

abbrev Core (n : ℕ) := ℝ × ℝ × Space n
abbrev Chart (n : ℕ) := Core n × ℝ

def unpack {n : ℕ} (x : Chart n × ℝ) : Duo × Duo × Space n :=
  ((x.1.1.1,x.2),(x.1.2,x.1.1.2.1),x.1.1.2.2)

theorem unpackVolume {n : ℕ} : MeasurePreserving (unpack (n:=n)) := by
  have t : MeasurePreserving (fun x : Chart n => (x.1.1,x.2,x.1.2)) :=
    ((MeasurePreserving.id volume).prod swapVolume).comp reassociateVolume
  exact ((MeasurePreserving.id volume).prod groupVolume).comp
    (pairVolume.comp (t.prod (MeasurePreserving.id volume)))

#print axioms swapVolume
#print axioms reassociateVolume
#print axioms groupVolume
#print axioms pairVolume
#print axioms putVolume
#print axioms unpackVolume
end BoxCount
