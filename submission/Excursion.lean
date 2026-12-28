import StripMeasure

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

def excursion (N Y : ℝ) : Set ℝ :=
  Set.Ioc 0 1 ∩ {s | Y<latticeMax N s}

theorem excursionMeasurable {N : ℝ} (hn : 0<N) (Y : ℝ) :
    MeasurableSet (excursion N Y) :=
  measurableSet_Ioc.inter (isOpen_lt continuous_const (maxContinuous hn)).measurableSet

theorem excursion_cover {N Y : ℝ} (hn : 1≤N) (hy : 1≤Y) :
    excursion N Y ⊆ ⋃ q ∈ Icc 1 ⌊N/Y⌋₊, strip q (1/(N*Y)) := by
  have h : 0<N := by linarith
  have y : 0<Y := by linarith
  rintro s ⟨hs,hz⟩
  change Y < latticeMax N s at hz
  obtain ⟨q,p,w,e⟩ := realizes h s
  have nz : (q:ℤ)≠0 ∨ p≠0 := by omega
  rw [e,rowInv,←one_div] at hz
  have a := rowLen_pos h s nz
  have b : rowLen N s q p<1/Y := by
    rw [lt_div_iff₀ y,mul_comm]
    exact (lt_div_iff₀ a).mp hz
  have c : q≠0 := by
    intro he
    have t : (1:ℝ)≤|(p:ℝ)| := by
      simpa only [Int.cast_one,Int.cast_abs] using
        (Int.cast_le (R:=ℝ)).mpr (show (1:ℤ)≤|p| by rw [←Int.natCast_natAbs];omega)
    rw [he,Nat.cast_zero,rowLen_base h] at b
    exact (not_lt.mpr ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hy).trans
      (by simpa using one_le_mul_of_one_le_of_one_le hn t))) b
  have k := pow_le_pow_left₀ a.le b.le 2
  rw [rowLen_sq,Int.cast_natCast] at k
  obtain ⟨l,r⟩ := denominatorBound h y k
  exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr
    ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor l⟩,hs,p,r⟩⟩

theorem excursion_bound {N Y : ℝ} (hn : 1≤N) (hy : 1≤Y) :
    periodMeasure.real (excursion N Y) ≤ 2/Y^2 := by
  have h : 0<N := by linarith
  have y : 0<Y := by linarith
  apply (measureReal_mono (μ:=periodMeasure) (excursion_cover hn hy) (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have r : 0≤1/(N*Y) := by positivity
  apply (sum_le_sum (s:=Icc 1 ⌊N/Y⌋₊) (fun q hq => strip_volume (mem_Icc.mp hq).1 r)).trans
  rw [sum_const,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact tailCost h y (Nat.floor_le (by positivity))

#print axioms excursionMeasurable
#print axioms excursion_cover
#print axioms excursion_bound
end BoxCount
