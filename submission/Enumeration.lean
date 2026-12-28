import IntegerThreshold
open Finset Filter
namespace BoxCount

variable {n A : ℕ}

def markedPoints (A : ℕ) (f : Estimates n) (k : ℕ) : Finset (Fin (n+1) → ℤ) :=
  let l := k / (100*(n+2))
  (Fintype.piFinset (fun _ => Finset.Ico (0:ℤ) ((A:ℤ)*2^k))).filter fun p =>
    (thresholdInt n l:ℚ) ≤ f l p

def ordered {α : Type} (a : α ↪ List ℤ) (P : Finset α) : List α :=
  letI : LinearOrder α := LinearOrder.lift' a a.injective
  P.sort

theorem orderedSpec {α : Type} (a : α ↪ List ℤ) (P : Finset α) :
    (ordered a P).Nodup ∧ ∀ p, p ∈ ordered a P ↔ p ∈ P := by
  unfold ordered
  exact ⟨sort_nodup _ _,fun _ => mem_sort _⟩

def markList (A : ℕ) (f : Estimates n) (k : ℕ) : List (Fin (n+1) → ℤ) :=
  ordered ⟨List.ofFn,List.ofFn_injective⟩ (markedPoints A f k)

theorem markMembership (A : ℕ) (f : Estimates n) (k : ℕ) :
    (markList A f k).Nodup ∧ ∀ p, p ∈ markList A f k ↔ p ∈ markedPoints A f k :=
  orderedSpec ⟨List.ofFn,List.ofFn_injective⟩ _

theorem exactEnumeration (hn : 2≤n) (A : ℕ) (f : Estimates n) :
    enumerates A f (markList A f) := by
  apply Eventually.of_forall
  intro l
  let k := meshBlock (n+1)*l
  have e : k/(100*(n+2))=l := Nat.mul_div_cancel_left l (by positivity : 0<100*(n+2))
  refine ⟨(markMembership _ _ _).1,?_⟩
  intro p
  rw [(markMembership A f k).2,markedPoints,mem_filter,Fintype.mem_piFinset,
    thresholdExact hn]
  simp only [mem_Ico,e,inGrid]
  push_cast
  norm_cast


theorem enumeratedEndpoints {H : ℕ} {d : Decoder (n+1)} {tag : Fin (2^H)}
    {x : Ratios (n+1)} {f : Estimates n} (hn : 2≤n) (hA : 0<A)
    (u : accurate A f) (reader : readsList d H tag (markList A f))
    (g : ∀ i, 0≤x i ∧ x i<A) (r : restricted d x) :
    ∀ᶠ l in atTop, ∀ w : ProductCode n (2^l),
      earlyScore (decodeFactors w) (readLetter w.2) (startTime l) 1 x ≤ 2*threshold n l ∧
      ∀ t : ℝ, 1≤t → t≤1+2^⌈((n:ℝ)+1/10)*l⌉₊ →
        ‖deviation (decodeFactors w) (readLetter w.2) 1 t x‖ ≤ 3*threshold n l :=
  allEndpoints hn hA u (exactEnumeration hn A f) reader g r

#print axioms orderedSpec
#print axioms markMembership
#print axioms exactEnumeration
#print axioms enumeratedEndpoints
end BoxCount
