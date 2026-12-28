import VolumeShuffle

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ}

def exchange (b : Bool) (x y : Duo) := if b then y else x

def together (b : Bool) (p q : Duo) (z : Space n) : Space (n+2) :=
  Fin.cons (exchange b p q) (Fin.cons (exchange b q p) z)

def place (b : Bool) (z : Chart n) (v : ℝ) :=
  together b (rotatePair (z.1.1,v)) (rotatePair (z.2,z.1.2.1)) z.1.2.2

theorem togetherVolume (b : Bool) :
    MeasurePreserving (fun x : Duo × Duo × Space n => together b x.1 x.2.1 x.2.2) := by
  have h := (putVolume (n:=n+1)).comp ((MeasurePreserving.id volume).prod
    (putVolume (n:=n)))
  cases b
  · exact h
  exact h.comp (reassociateVolume.comp ((swapVolume.prod (MeasurePreserving.id volume)).comp groupVolume))

theorem placeVolume (b : Bool) : MeasurePreserving (Function.uncurry (place (n:=n) b)) :=
  (togetherVolume b).comp ((rotatePreserving.prod
    (rotatePreserving.prod (MeasurePreserving.id volume))).comp unpackVolume)

theorem togetherCont (b : Bool) :
    Continuous (fun x : Duo × Duo × Space n => together b x.1 x.2.1 x.2.2) := by
  unfold together
  apply Continuous.finCons (A:=fun _ => Duo)
  · cases b <;> simp only [exchange,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  apply Continuous.finCons (A:=fun _ => Duo)
  · cases b <;> simp only [exchange,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  fun_prop

theorem placeCont (b : Bool) : Continuous (Function.uncurry (place (n:=n) b)) := by
  apply (togetherCont b).comp (f:=fun z : Chart n × ℝ =>
    (rotatePair (z.1.1.1,z.2),rotatePair (z.1.2,z.1.1.2.1),z.1.1.2.2))
  unfold rotatePair;fun_prop

theorem placeContLast (b : Bool) (z : Chart n) : Continuous (place b z) :=
  (placeCont b).comp (continuous_const.prodMk continuous_id)

#print axioms togetherVolume
#print axioms placeVolume
#print axioms togetherCont
#print axioms placeCont
#print axioms placeContLast
end BoxCount
