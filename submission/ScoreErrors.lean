import TableProducts

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

variable {n m : ℕ} {M L A : ℝ} {h : ℚ} {F : Factors n} {g : ℝ → ℂ}
    {V : Table n} {u : Lookup} {x : Fin n → ℚ}


theorem approximateSize {b : ℂ} {v : PairQ} {R : ℝ}
    (p : 0<h) (d : ‖b-embedQ v‖≤R) :
    |‖b‖-(normQ h v:ℝ)|≤R+h :=
  (abs_sub_le _ ‖embedQ v‖ _).trans
    (add_le_add ((abs_norm_sub_norm_le _ _).trans d) (normQerror p v))

theorem shortError (k : ∀ i, Tracks M L h (F i) (V i)) (z : Tracks M L h g u)
    (hm : 0≤M) (l : 0≤L) (p : 0<h) (a : 1≤A) (d : ∀ i, |(x i:ℝ)|≤A)
    {q : ℚ} {s : ℕ} (e : (q:ℝ)+s*(h:ℝ)=1) :
    |earlyScore F g q 1 (fun i => x i)-(shortQ V u x h q s:ℝ)| ≤
      (roundCost n M L A h+h)*(s*(h:ℝ)) := by
  have c := (product_fixed (fun i => (k i).cont) z.cont (fun i => (x i:ℝ))).norm
  let y := fun i : ℕ => (normQ h (sampleQ V u x (q+i*h)):ℝ)
  have w (i : ℕ) (t : ℝ) (r : |t-((q:ℝ)+i*(h:ℝ))|≤h) :
      ‖‖testProduct F g t (fun j => (x j:ℝ))‖-y i‖≤roundCost n M L A h+h := by
    rw [Real.norm_eq_abs]
    apply approximateSize p
    apply sampleError k z hm l p a d
    simpa using r
  have b := leftError c (by exact_mod_cast p.le : 0≤(h:ℝ)) w s
  rw [e,Real.norm_eq_abs] at b
  simpa only [earlyScore,shortQ,Rat.cast_sum,Rat.cast_mul,smul_eq_mul,y] using b

theorem longError (k : ∀ i, Tracks M L h (F i) (V i)) (z : Tracks M L h g u)
    (hm : 0≤M) (l : 0≤L) (p : 0<h) (a : 1≤A) (d : ∀ i, |(x i:ℝ)|≤A)
    (e : (m:ℝ)*h=1) (j : ℕ) :
    |‖deviation F g 1 (1+j*(h:ℝ)) (fun i => x i)‖-(longQ V u x h m j:ℝ)| ≤
      2*roundCost n M L A h*(j*(h:ℝ))+h := by
  let y := fun i : ℕ => sampleQ V u x (1+i*h)
  have w (i : ℕ) (t : ℝ) (r : |t-(1+i*(h:ℝ))|≤h) :
      ‖testProduct F g t (fun l => (x l:ℝ))-embedQ (y i)‖≤roundCost n M L A h := by
    apply sampleError k z hm l p a d
    simpa using r
  have c := product_fixed (fun i => (k i).cont) z.cont (fun i => (x i:ℝ))
  have v : 0≤(h:ℝ) := by exact_mod_cast p.le
  have b := leftError c v w j
  apply approximateSize p
  rw [deviation,map_sub,scaleEmbed,Rat.cast_mul,Rat.cast_natCast,add_sub_cancel_left,
    leftEmbed,sub_sub_sub_comm,←smul_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤j*(h:ℝ))]
  apply (add_le_add b (mul_le_mul_of_nonneg_left (averageError k z hm l p a e)
    (by positivity : 0≤j*(h:ℝ)))).trans
  exact le_of_eq (by ring)

#print axioms approximateSize
#print axioms shortError
#print axioms longError
end BoxCount
