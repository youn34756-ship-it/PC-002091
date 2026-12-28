import SampleBounds

open MeasureTheory Filter Finset
namespace BoxCount

variable {n m : ℕ} {M L A : ℝ} {h : ℚ} {F : Factors n} {g : ℝ → ℂ}
    {V : Table n} {u : Lookup} {x : Fin n → ℚ}


def sampleQ (V : Table n) (u : Lookup) (x : Fin n → ℚ) (q : ℚ) :=
  timesQ (prodQ (fun i => V i (q*x i))) (u q)

def averageQ (V : Table n) (u : Lookup) (h : ℚ) (m : ℕ) :=
  timesQ (prodQ (fun i => meanQ h m (V i))) (meanQ h m u)

noncomputable def roundCost (n : ℕ) (M L A h : ℝ) := (n+1:ℝ)*M^n*(L*(A*h)+h)

theorem sampleError (k : ∀ i, Tracks M L h (F i) (V i)) (z : Tracks M L h g u)
    (hm : 0≤M) (l : 0≤L) (p : 0<h) (a : 1≤A) (d : ∀ i, |(x i:ℝ)|≤A)
    {q : ℚ} {t : ℝ} (e : |t-q|≤h) :
    ‖testProduct F g t (fun i => x i)-embedQ (sampleQ V u x q)‖ ≤ roundCost n M L A h := by
  have j : 0<(h:ℝ) := by exact_mod_cast p
  have b : 0<A := by linarith
  rw [testProduct,sampleQ,timesEmbed,prodEmbed,roundCost]
  apply allFactors hm (by positivity) _ _ _ _ (z.size _)
    (trackStep z l (e.trans (le_mul_of_one_le_left j.le a)))
    (fun i => (k i).size _) (fun i => (k i).bound _)
  intro i
  apply trackStep (k i) l
  rw [Rat.cast_mul,←sub_mul,abs_mul,mul_comm A]
  exact mul_le_mul e (d i) (abs_nonneg _) j.le

theorem averageError (k : ∀ i, Tracks M L h (F i) (V i)) (z : Tracks M L h g u)
    (hm : 0≤M) (l : 0≤L) (p : 0<h) (a : 1≤A) (e : (m:ℝ)*h=1) :
    ‖productMean F g-embedQ (averageQ V u h m)‖ ≤ roundCost n M L A h := by
  have j : 0<(h:ℝ) := by exact_mod_cast p
  rw [productMean,averageQ,timesEmbed,prodEmbed,roundCost]
  apply (allFactors hm (by positivity : 0≤L*h+h) _ _ _ _ (meanSizes z p e).1
    (meanError z l p e) (fun i => (meanSizes (k i) p e).1)
    (fun i => (meanSizes (k i) p e).2) (fun i => meanError (k i) l p e)).trans
  have w := le_mul_of_one_le_left j.le a
  gcongr

def shortQ (V : Table n) (u : Lookup) (x : Fin n → ℚ) (h a : ℚ) (s : ℕ) : ℚ :=
  ∑ i ∈ range s, h*normQ h (sampleQ V u x (a+i*h))

def longQ (V : Table n) (u : Lookup) (x : Fin n → ℚ) (h : ℚ) (m j : ℕ) : ℚ :=
  normQ h (leftQ h j (fun i => sampleQ V u x (1+i*h)) - scaleQ (j*h) (averageQ V u h m))

#print axioms sampleError
#print axioms averageError
end BoxCount
