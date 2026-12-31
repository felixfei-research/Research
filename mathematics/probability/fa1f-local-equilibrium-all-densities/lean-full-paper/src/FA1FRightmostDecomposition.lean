import FA1FPinnedLeftMirror
import FA1FRingFlatForm
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

theorem productWeight_snoc {X : Type*} (π : X→ℝ) (k : ℕ) (x : X) (z : Fin k→X) :
    productWeight π (k+1) (Fin.snoc z x)=π x*productWeight π k z := by
  unfold productWeight
  rw [Fin.prod_univ_castSucc]
  simp [mul_comm]

theorem weightedMean_pi_snoc {X : Type*} [Fintype X] (π : X→ℝ) (k : ℕ)
    (f : (Fin (k+1)→X)→ℝ) :
    weightedMean (productWeight π (k+1)) f =
      weightedMean π (fun x=>weightedMean (productWeight π k) (fun z=>f (Fin.snoc z x))) := by
  have E : weightedMean (productWeight π (k+1)) f =
      weightedMean (fun p:X×(Fin k→X)=>π p.1*productWeight π k p.2) (fun p=>f (Fin.snoc p.2 p.1)) := by
    unfold weightedMean
    exact (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k+1)=>X))
      (fun p=>π p.1*productWeight π k p.2*f (Fin.snoc p.2 p.1))
      (fun z=>productWeight π (k+1) z*f z) (fun p=>by
        change π p.1*productWeight π k p.2*f (Fin.snoc p.2 p.1)=
          productWeight π (k+1) (Fin.snoc p.2 p.1)*f (Fin.snoc p.2 p.1)
        rw [productWeight_snoc])).symm
  rw [E,weightedMean_product π (productWeight π k) (fun x z=>f (Fin.snoc z x))]

def rightmostState (k t : ℕ) (z : Fin t→Bool) (i : Fin k) : Bool :=
  if h : i.val<t then z ⟨i.val,h⟩ else if i.val=t then true else false

theorem rightmostState_last (k : ℕ) (z : Fin k→Bool) :
    rightmostState (k+1) k z=Fin.snoc z true := by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [rightmostState]
  · simp [rightmostState,j.isLt]

theorem rightmostState_snoc_false {k t : ℕ} (ht : t<k) (z : Fin t→Bool) :
    rightmostState (k+1) t z=Fin.snoc (rightmostState k t z) false := by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [rightmostState,not_lt.mpr ht.le,ht.ne.symm]
  · simp [rightmostState]

theorem rightmostState_vacancy {k t : ℕ} (ht : t<k) (z : Fin t→Bool) :
    rightmostState k t z ⟨t,ht⟩=true := by simp [rightmostState]

theorem rightmostState_nonempty {k t : ℕ} (ht : t<k) (z : Fin t→Bool) :
    flatNonempty (rightmostState k t z) := ⟨⟨t,ht⟩,rightmostState_vacancy ht z⟩

theorem flatNonempty_snoc_true {k : ℕ} (z : Fin k→Bool) : flatNonempty (Fin.snoc z true) :=
  ⟨Fin.last k,Fin.snoc_last _ _⟩

theorem flatNonempty_snoc_false {k : ℕ} (z : Fin k→Bool) :
    flatNonempty (Fin.snoc z false) ↔ flatNonempty z := by
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun j=>?_) i hi
    · simp
    · intro h;exact ⟨j,by simpa using h⟩
  · rintro ⟨i,hi⟩;exact ⟨i.castSucc,by simpa using hi⟩

theorem rightmost_decomposition (q : ℝ) (k : ℕ) (F : (Fin k→Bool)→ℝ) :
    weightedMean (productWeight (spinWeight q) k) (fun x=>if flatNonempty x then F x else 0) =
      ∑ t∈Finset.range k,q*(1-q)^(k-1-t)*
        weightedMean (productWeight (spinWeight q) t) (fun z=>F (rightmostState k t z)) := by
  induction k with
  | zero => simp [weightedMean,flatNonempty]
  | succ k ih =>
    rw [weightedMean_pi_snoc,Finset.sum_range_succ]
    have E : weightedMean (spinWeight q) (fun x=>weightedMean (productWeight (spinWeight q) k)
          (fun z=>if flatNonempty (Fin.snoc z x) then F (Fin.snoc z x) else 0)) =
        q*weightedMean (productWeight (spinWeight q) k) (fun z=>F (Fin.snoc z true))+
        (1-q)*weightedMean (productWeight (spinWeight q) k)
          (fun z=>if flatNonempty z then F (Fin.snoc z false) else 0) := by
      conv_lhs=>unfold weightedMean
      rw [Fintype.sum_bool]
      simp [weightedMean,spinWeight,flatNonempty_snoc_true,flatNonempty_snoc_false]
    rw [E,ih (fun z=>F (Fin.snoc z false))]
    simp_rw [rightmostState_last]
    rw [show k+1-1-k=0 by omega,pow_zero,mul_one]
    rw [Finset.mul_sum,add_comm]
    congr 1
    apply Finset.sum_congr rfl;intro t ht
    have ht' := Finset.mem_range.mp ht
    simp_rw [←rightmostState_snoc_false ht']
    rw [show k+1-1-t=(k-1-t)+1 by omega,pow_succ]
    ring

#print axioms rightmost_decomposition
end FA1FLine
