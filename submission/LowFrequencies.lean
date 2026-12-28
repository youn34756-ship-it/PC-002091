import TensorTests

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n l : ℕ} {x : Ratios (n+1)}

def testRadius (n l : ℕ) := radius (2^l) (smallExponent (n+2))
def lowRadius (n l : ℕ) := freqLimit n (2^l)

def asLetter {N : ℝ} (rev : Bool) (w : ModePair) (h : w∈squarePairs (freqLimit n N)) :
    Letter n N :=
  let p := mem_product.mp h
  (rev,some (⟨w.1,mem_Icc.mp p.1⟩,⟨w.2,mem_Icc.mp p.2⟩))

def codedSite (rev : Bool) {v : Site (n+2)} (h : v∈sites (n+2) (lowRadius n l)) :
    ProductCode n (2^l) :=
  ((fun i => asLetter rev (v i.succ) (siteMem.mp h i.succ)),asLetter rev (v 0) (siteMem.mp h 0))

theorem lowPrimitive (hn : 2≤n) (d : testLimits x) :
    ∀ᶠ l in atTop, ∀ (rev : Bool) (v : Site (n+2)), v∈sites (n+2) (lowRadius n l) →
      ∀ T : ℝ, startTime l≤T → T≤upperTime n l →
      ‖∫ t in startTime l..T, tested (2^l) (testRadius n l) rev v x t‖≤6*threshold n l := by
  filter_upwards [allPrimitives hn d] with l e
  intro rev v h T a b
  let w := codedSite (l:=l) rev h
  have c := product_fixed (F:=coordTests (2^l) (testRadius n l) rev v)
    (fun _ => factorCont _ _ _ _) (factorCont (2^l) (testRadius n l) rev (v 0)) x
  unfold tested
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  exact e w T a b

theorem lowCount (n : ℕ) {N : ℝ} (h : 1≤N) :
    ((sites (n+2) (freqLimit n N)).card:ℝ) ≤ 9^(n+2)*N^((3:ℝ)/500) := by
  have p : 0<N := by linarith
  have q : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  let S := N^(3*smallExponent (n+2))
  have e : 1≤S := Real.one_le_rpow h (by positivity)
  have u : (freqLimit n N:ℝ)≤S := Nat.floor_le (by linarith)
  have v : (width (freqLimit n N):ℝ) ≤ 3*S := by
    unfold width
    push_cast
    linarith
  have y : 3*smallExponent (n+2)*(↑(2:ℕ):ℝ)*(↑(n+2:ℕ):ℝ)=3/500 := by
    unfold smallExponent
    have j : 0<(↑(n+2:ℕ):ℝ) := by positivity
    field_simp
    norm_num
  rw [siteSize,Nat.cast_pow,Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) v 2) (n+2)).trans
  unfold S
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast p.le,←Real.rpow_mul_natCast p.le,y]
  norm_num

#print axioms lowPrimitive
#print axioms lowCount
end BoxCount
