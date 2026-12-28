import GridCharacters

open MeasureTheory Filter Finset
noncomputable section
namespace BoxCount

abbrev Site (d : ℕ) := Fin d → ModePair

def sites (d R : ℕ) := Fintype.piFinset (fun _ : Fin d => squarePairs R)

def pairChar (R : ℕ) (v z : ModePair) :=
  phase (((v.1:ℝ)*z.1+v.2*z.2)/(2*R+1))

variable {d R : ℕ}

def kernel (R : ℕ) (v z : Site d) := ∏ i, pairChar R (v i) (z i)

theorem siteSize (d R : ℕ) : (sites d R).card = (width R ^ 2)^d := by
  simp [sites,Fintype.card_piFinset,squareSize,width]

theorem siteMem {z : Site d} : z∈sites d R ↔ ∀ i, z i∈squarePairs R :=
  Fintype.mem_piFinset

theorem pairNorm (R : ℕ) (v z : ModePair) : ‖pairChar R v z‖=1 := norm_phase _

theorem kernelNorm (R : ℕ) (v z : Site d) : ‖kernel R v z‖=1 := by
  simp [kernel,norm_prod,pairNorm]

theorem kernelAdd (R : ℕ) (v y z : Site d) :
    kernel R v (y+z)=kernel R v y * kernel R v z := by
  rw [kernel,kernel,kernel,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [pairChar,pairChar,pairChar,←phase_add]
  simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,Int.cast_add]
  congr 1;ring

theorem pairOrtho {z y : ModePair} (hz : z∈squarePairs R) (hy : y∈squarePairs R) :
    ∑ v ∈ squarePairs R, pairChar R v (z-y) =
      if z=y then (width R:ℂ)^2 else 0 := by
  have u : z.1∈axis R ∧ z.2∈axis R := mem_product.mp hz
  have w : y.1∈axis R ∧ y.2∈axis R := mem_product.mp hy
  have e (a b : ℤ) : pairChar R (a,b) (z-y) =
      phase (a*(((z.1:ℝ)-y.1)/width R))*phase (b*(((z.2:ℝ)-y.2)/width R)) := by
    rw [pairChar,←phase_add]
    simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,width]
    push_cast;congr 1;ring
  change ∑ v ∈ axis R ×ˢ axis R, pairChar R v (z-y)=_
  rw [sum_product]
  simp only [e,←mul_sum,←sum_mul,axisOrtho u.1 w.1,axisOrtho u.2 w.2]
  simp only [Prod.ext_iff,sq]
  split_ifs <;> simp_all

theorem siteOrtho {z y : Site d} (hz : z∈sites d R) (hy : y∈sites d R) :
    ∑ v ∈ sites d R, kernel R v (z-y) =
      if z=y then ((sites d R).card:ℂ) else 0 := by
  have e := prod_univ_sum (fun _ : Fin d => squarePairs R)
    (fun i v => pairChar R v (z i-y i))
  change (∑ v ∈ Fintype.piFinset (fun _ : Fin d => squarePairs R),
    ∏ i, pairChar R (v i) (z i-y i))=_
  rw [←e]
  simp only [fun i => pairOrtho (siteMem.mp hz i) (siteMem.mp hy i),prod_ite_zero,
    mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin,siteSize,Nat.cast_pow]
  simp only [←funext_iff]

#print axioms siteSize
#print axioms siteMem
#print axioms pairNorm
#print axioms kernelNorm
#print axioms kernelAdd
#print axioms pairOrtho
#print axioms siteOrtho
end BoxCount
