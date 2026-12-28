import EndpointCost

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

theorem nearestTime {m : ℕ} {h t : ℝ} (hh : 0<h) (p : 1≤t) (q : t≤1+2^m*h) :
    ∃ j : ℕ, j≤2^m ∧ |t-(1+j*h)| ≤ h := by
  let j := ⌊(t-1)/h⌋₊
  have e : (j:ℝ)≤(t-1)/h := Nat.floor_le (div_nonneg (by linarith) hh.le)
  have w : (t-1)/h≤(2:ℝ)^m := (div_le_iff₀ hh).mpr (by linarith)
  have u : (t-1)/h<(j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j,by exact_mod_cast e.trans w,?_⟩
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hh).mp e,(div_lt_iff₀ hh).mp u]

variable {n A H : ℕ} {f : Estimates n} {L : ℕ → List (Fin (n+1) → ℤ)}
    {d : Decoder (n+1)} {tag : Fin (2^H)} {x : Ratios (n+1)}

theorem allEndpoints (hn : 2≤n) (hA : 0<A)
    (u : accurate A f) (v : enumerates A f L) (reader : readsList d H tag L)
    (g : ∀ i, 0≤x i ∧ x i<A) (r : restricted d x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
      ∀ t : ℝ, 1≤t → t≤1+2^⌈((n:ℝ)+1/10)*l⌉₊ →
        ‖deviation (decodeFactors w) (readLetter w.2) 1 t x‖ ≤ 3*threshold n l := by
  have p : 0<smallExponent (n+2) := by unfold smallExponent;positivity
  have b : smallExponent (n+2)≤1/4 := by
    unfold smallExponent
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨C,c⟩ := uniformProfile p b
  filter_upwards [pointwiseTests hn hA u v reader g r, endpointSmall n,levelLarge hn]
    with l bound small level
  intro w
  refine ⟨(bound w).1,?_⟩
  intro t ht ht'
  rw [←stepSize] at ht'
  obtain ⟨j,hj,e⟩ := nearestTime (by unfold timeStep;positivity) ht ht'
  have h : 1≤(2:ℝ)^l := one_le_pow₀ (by norm_num)
  obtain ⟨B,_,_,k⟩ := (commonControl (show 0<n+2 by omega)).choose_spec.2 _ h
  have a := codeValid w
  have z := endpointCost (F:=decodeFactors w) (g:=readLetter w.2)
    (by positivity : 0≤25*((2:ℝ)^l)^2) (fun i => (c _ h _ (a.1 i)).2.2.1)
    (c _ h _ a.2).2.2.1 (a:=1+j*timeStep n l) (b:=t) x
  have y := z.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans small)
  rw [cutDeviation (F:=decodeFactors w) (fun i => k _ (a.1 i)) (k _ a.2) 1 (1+j*timeStep n l)]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((bound w).2 j hj) y).trans
  unfold threshold
  linarith

#print axioms nearestTime
#print axioms allEndpoints
end BoxCount
