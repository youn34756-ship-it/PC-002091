import WaveControl

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def radius (N δ : ℝ) := ⌈N*N^δ⌉₊

theorem radiusBounds {N δ : ℝ} (hn : 1≤N) (hp : 0<δ) (hd : δ≤1/4) :
    1≤N^δ ∧ (N^δ)^4≤N ∧ 1≤(radius N δ:ℝ) ∧
    (radius N δ:ℝ)≤2*N*N^δ ∧ 2*(radius N δ:ℝ)+1≤5*N*N^δ ∧
    ((radius N δ:ℝ)^2)^(δ/4) ≤ 4*N^δ := by
  have h : 0<N := by linarith
  have u := Real.one_le_rpow hn hp.le
  have v : (N^δ)^4≤N := by
    rw [←Real.rpow_mul_natCast h.le]
    convert Real.rpow_le_rpow_of_exponent_le hn (show δ*(↑(4:ℕ):ℝ)≤1 by push_cast;linarith) using 1
    rw [Real.rpow_one]
  have w := one_le_mul_of_one_le_of_one_le hn u
  have z : N*N^δ ≤ (radius N δ:ℝ) := Nat.le_ceil _
  have y : (radius N δ:ℝ) < N*N^δ+1 := Nat.ceil_lt_add_one (by positivity)
  have r : (radius N δ:ℝ) ≤ 2*N*N^δ := by linarith
  refine ⟨u,v,w.trans z,r,by linarith,?_⟩
  have r' : (radius N δ:ℝ) ≤ 2*N^2 := by
    have f : N^δ ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn (show δ≤1 by linarith)
    apply r.trans
    nlinarith [mul_le_mul_of_nonneg_left f h.le]
  have b : (radius N δ:ℝ)^2 ≤ 4*N^4 := by
    convert pow_le_pow_left₀ (by positivity) r' 2 using 1;ring
  apply (Real.rpow_le_rpow (by positivity) b (show 0≤δ/4 by linarith)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_natCast_mul h.le]
  push_cast
  rw [show 4*(δ/4)=δ by ring]
  have a : (4:ℝ)^(δ/4)≤4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (show δ/4≤1 by linarith)
  gcongr

theorem sizeMargins {N δ : ℝ} (hn : 1≤N) (hp : 0<δ) (hd : δ≤1/4) :
    let R := radius N δ
    (2*(R:ℝ)+1)^2*(1/N)≤25*N^2 ∧
    (2*(R:ℝ)+1)^2*(1/N*(2*Real.pi*R^2))≤200*Real.pi*N^4 := by
  obtain ⟨u,v,_,r,w,_⟩ := radiusBounds hn hp hd
  have h : 0<N := by linarith
  have e : (N^δ)^2≤N := (pow_le_pow_right₀ u (by decide : 2≤4)).trans v
  constructor
  · calc
      _ ≤ (5*N*N^δ)^2*(1/N) := by gcongr
      _ = 25*N*(N^δ)^2 := by field_simp;norm_num
      _ ≤ 25*N*N := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (5*N*N^δ)^2*(1/N*(2*Real.pi*(2*N*N^δ)^2)) := by gcongr
      _ = 200*Real.pi*N^3*(N^δ)^4 := by field_simp;ring
      _ ≤ 200*Real.pi*N^3*N := by gcongr
      _ = _ := by ring

#print axioms radiusBounds
#print axioms sizeMargins
end BoxCount
