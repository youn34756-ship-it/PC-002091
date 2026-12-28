import ScaleBounds

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem trigEnergy {δ : ℝ} (hp : 0<δ) (hd : δ≤1/4) :
    ∃ C : ℝ, 1≤C ∧ ∀ N : ℝ, 1≤N → ∀ a b : ℤ,
      (∫ x in (0:ℝ)..1, ‖trigTest N (radius N δ) a b x‖^2) ≤ C*(N^δ)^3 := by
  obtain ⟨C,c,g⟩ := polyEnergy (show 0<δ/4 by linarith)
  refine ⟨25*(4+4*C),by linarith,?_⟩
  intro N hn a b
  obtain ⟨u,_,_,_,w,r⟩ := radiusBounds hn hp hd
  have h : 0<N := by linarith
  let R := radius N δ
  have p : 0<C := by linarith
  have t : 4+C*((R:ℝ)^2)^(δ/4) ≤ (4+4*C)*N^δ := by
    unfold R;linarith [mul_le_mul_of_nonneg_left r p.le]
  have f : (2*(R:ℝ)+1)*(1/N) ≤ 5*N^δ := by
    rw [←mul_div_assoc, mul_one,div_le_iff₀ h];unfold R;linarith
  apply (g R (weight N R a b) (1/N) (fun z _ => (weight_size h R a b z).le)).trans
  calc
    _ ≤ ((4+4*C)*N^δ)*(5*N^δ)^2 := by gcongr
    _ = _ := by ring

theorem trigSum {R : ℕ} {N : ℝ} (h : 0<N) (a b : ℤ) :
    (∑' n : ℤ, ‖coefficient (trigTest N R a b) n‖*rootWeight n)^2 ≤
    (∫ x in (0:ℝ)..1, ‖trigTest N R a b x‖^2) * (2*(1+Real.log ((R:ℝ)^2))) := by
  let f := trigTest N R a b
  have m : MemLp f 2 (volume.restrict (Set.Ioc (0:ℝ) 1)) :=
    MemLp.of_bound (poly_cont _ _).aestronglyMeasurable _
      (ae_of_all _ (polyBound (I:=squarePairs R) (fun z _ => (weight_size h R a b z).le)))
  have z : window (R^2)=bands R := by simp [window,bands]
  rw [tsum_eq_sum (s:=window (R^2))]
  · rw [←Nat.cast_pow];exact weightedEstimate (R^2) m
  · intro n hn;rw [z] at hn
    rw [trigTest,outsideBands R _ hn,norm_zero,zero_mul]

theorem trigBounds {δ : ℝ} (hp : 0<δ) (hd : δ≤1/4) :
    ∃ C : ℝ, 1≤C ∧ ∀ N : ℝ, 1≤N → ∀ a b : ℤ,
      let f := trigTest N (radius N δ) a b
      (∫ x in (0:ℝ)..1, ‖f x‖^2) ≤ C*(N^δ)^3 ∧
      (∑' n : ℤ, ‖coefficient f n‖*rootWeight n)^2 ≤ C*(N^δ)^3*
        (2*(1+Real.log ((radius N δ:ℝ)^2))) ∧
      (∀ x, ‖f x‖≤25*N^2) ∧
      (∀ x y, ‖f x-f y‖≤200*Real.pi*N^4*|x-y|) ∧
      Function.Periodic f 1 ∧ Continuous f := by
  obtain ⟨C,c,g⟩ := trigEnergy hp hd
  refine ⟨C,c,?_⟩
  intro N hn a b
  have h : 0<N := by linarith
  have t := (radiusBounds hn hp hd).2.2.1
  have p := Real.log_nonneg (one_le_pow₀ t (n:=2))
  have u := g N hn a b
  obtain ⟨w,r⟩ := sizeMargins hn hp hd
  refine ⟨u,(trigSum h a b).trans (mul_le_mul_of_nonneg_right u (by positivity)),?_,?_,?_,
    poly_cont _ _⟩
  · intro x
    apply (polyBound (I:=squarePairs (radius N δ)) (fun z _ => (weight_size h _ a b z).le) x).trans
    rw [squareSize];push_cast;exact w
  · intro x y
    apply (trig_lip h _ a b x y).trans
    rw [←mul_assoc (1/N),←mul_assoc]
    exact mul_le_mul_of_nonneg_right r (abs_nonneg _)
  · intro x
    simp only [trigTest,poly,period_wave]

#print axioms trigEnergy
#print axioms trigSum
#print axioms trigBounds
end BoxCount
