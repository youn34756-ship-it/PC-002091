import LeftSums

open MeasureTheory Filter Finset
namespace BoxCount

abbrev PairQ := ℚ × ℚ

noncomputable def embedQ : PairQ →+ ℂ where
  toFun z := ⟨z.1,z.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

def timesQ (u v : PairQ) : PairQ :=
  (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)

def scaleQ (q : ℚ) (u : PairQ) : PairQ := (q*u.1,q*u.2)

def unitQ : PairQ := (1,0)

def prodQ : {n : ℕ} → (Fin n → PairQ) → PairQ
  | 0,_ => unitQ
  | n+1,f => timesQ (f 0) (prodQ (n:=n) (fun i => f i.succ))

def leftQ (h : ℚ) (m : ℕ) (z : ℕ → PairQ) : PairQ :=
  ∑ i ∈ range m, scaleQ h (z i)

theorem timesEmbed (u v : PairQ) :
    embedQ (timesQ u v) = embedQ u * embedQ v := by
  apply Complex.ext <;> simp [embedQ,timesQ,Complex.mul_re,Complex.mul_im]

theorem scaleEmbed (q : ℚ) (u : PairQ) :
    embedQ (scaleQ q u) = (q:ℝ) • embedQ u := by
  apply Complex.ext <;> simp [embedQ,scaleQ]

theorem prodEmbed {n : ℕ} (f : Fin n → PairQ) :
    embedQ (prodQ f)=∏ i, embedQ (f i) := by
  induction n with
  | zero => apply Complex.ext <;> simp [prodQ,unitQ,embedQ]
  | succ n ih => rw [prodQ,timesEmbed,ih,Fin.prod_univ_succ]

theorem leftEmbed (h : ℚ) (m : ℕ) (z : ℕ → PairQ) :
    embedQ (leftQ h m z)=∑ i ∈ range m, (h:ℝ) • embedQ (z i) := by
  simp only [leftQ,map_sum,scaleEmbed]

def normQ (h : ℚ) (z : PairQ) : ℚ :=
  h * Nat.sqrt ⌊(z.1^2+z.2^2)/h^2⌋₊

theorem normQerror {h : ℚ} (hh : 0<h) (z : PairQ) :
    |‖embedQ z‖-(normQ h z:ℝ)|≤(h:ℝ) := by
  let a := (z.1^2+z.2^2)/h^2
  let r := Nat.sqrt ⌊a⌋₊
  have u : (r:ℚ)^2≤a := by
    have v : r^2≤⌊a⌋₊ := by rw [sq];exact Nat.sqrt_le _
    exact le_trans (by exact_mod_cast v : (r:ℚ)^2≤(⌊a⌋₊:ℚ))
      (Nat.floor_le (by unfold a;positivity))
  have v : a < ((r:ℚ)+1)^2 := by
    have t : ⌊a⌋₊ < (r+1)^2 := by rw [sq];exact Nat.sqrt_lt.mp (Nat.lt_succ_self r)
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.succ_le_of_lt t)
  have e : ‖embedQ z‖^2 = ((z.1^2+z.2^2:ℚ):ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [embedQ,sq]
  have p : (h:ℝ)>0 := by exact_mod_cast hh
  have l : ((h:ℝ)*r)^2≤‖embedQ z‖^2 := by
    rw [e,mul_comm,mul_pow]
    exact_mod_cast (le_div_iff₀ (by positivity : 0<h^2)).mp u
  have w : ‖embedQ z‖^2≤(((r:ℝ)+1)*h)^2 := by
    rw [e,mul_pow]
    exact_mod_cast ((div_lt_iff₀ (by positivity : 0<h^2)).mp v).le
  rw [normQ,Rat.cast_mul,Rat.cast_natCast]
  change |‖embedQ z‖-(h:ℝ)*r|≤_
  rw [abs_le]
  have j := le_of_sq_le_sq l (norm_nonneg _)
  have b := le_of_sq_le_sq w (by positivity)
  constructor <;> linarith

#print axioms timesEmbed
#print axioms scaleEmbed
#print axioms prodEmbed
#print axioms leftEmbed
#print axioms normQerror
end BoxCount
