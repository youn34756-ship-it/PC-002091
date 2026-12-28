import CenteredTest

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n : ℕ} {x : Ratios (n+1)}

theorem allPrimitives (hn : 2≤n) (d : testLimits x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l), ∀ t : ℝ, startTime l≤t → t≤upperTime n l →
      ‖deviation (decodeFactors w) (readLetter w.2) (startTime l) t x‖≤6*threshold n l := by
  filter_upwards [d,testMeans hn,levelLarge hn] with l e m y
  intro w t h u
  obtain ⟨a,b⟩ := e w
  obtain ⟨B,_,_,c⟩ := (commonControl (show 0<n+2 by omega)).choose_spec.2 _
    (one_le_pow₀ (n:=l) (by norm_num : (1:ℝ)≤2))
  have k := codeValid w
  have f := product_fixed (F:=decodeFactors w) (fun i => (c _ (k.1 i)).cont)
    (c _ k.2).cont x
  have p := (earlyTimes n l).1
  have q := (earlyTimes n l).2.1
  rcases le_total t 1 with s|s
  · exact (earlyCenter f p h s a (m w)).trans (by unfold threshold;linarith)
  rw [cutDeviation (F:=decodeFactors w) (fun i => c _ (k.1 i)) (c _ k.2)
    (startTime l) 1 t]
  apply (norm_add_le _ _).trans
  apply (add_le_add (earlyCenter f p q le_rfl a (m w)) (b t s (by linarith))).trans
  exact le_of_eq (by ring)

theorem arithmeticLimits (hn : 2≤n) (p : ∀ i, 0<x i) (g : arithmeticCondition x) :
    testLimits x :=
  rankEndpoints hn (fun i => (p i).le) (arithmeticIff.mp g)

#print axioms allPrimitives
#print axioms arithmeticLimits
end BoxCount
