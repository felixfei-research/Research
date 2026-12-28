import ASEPActualThreeDimensionalCapacity
import ASEPActualPairEnergyBound
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open ASEPTwoPin3 in
def rowPos (z:Site) (d t:ℤ) (v:X3) : PairSite :=
  ((z.1+sign z.1 t*v 0,z.2+sign z.2 d*v 1),(t,d-sign z.2 d*v 2))

theorem rowPos0 (z:Site) (d t:ℤ) : rowPos z d t 0=(z,(t,d)):=by simp [rowPos]

theorem rowPos_distinct (z:Site) (d t:ℤ) (ht:z≠(t,d)) (v:ASEPTwoPin3.X3) :
    (rowPos z d t v).1≠(rowPos z d t v).2 := by
  intro he
  apply ht
  apply Prod.ext
  · by_contra hh
    have h:=separatedCoord z.1 t (v 0) 0 hh
    simp only [Nat.cast_zero,mul_zero,sub_zero] at h
    exact h (congrArg Prod.fst he)
  · by_contra hh
    exact separatedCoord z.2 d (v 1) (v 2) hh (congrArg Prod.snd he)

theorem rowPos_inj (z:Site) (d:ℤ) : Function.Injective (fun p:ℤ×ASEPTwoPin3.X3=>rowPos z d p.1 p.2) := by
  intro p q h
  have ht:p.1=q.1:=congrArg (fun r:PairSite=>r.2.1) h
  have h₀:=congrArg (fun r:PairSite=>r.1.1) h
  have h₁:=congrArg (fun r:PairSite=>r.1.2) h
  have h₂:=congrArg (fun r:PairSite=>r.2.2) h
  simp only [rowPos] at h₀ h₁ h₂
  rw [ht] at h₀
  apply Prod.ext ht
  funext i
  fin_cases i
  · change p.2 0=q.2 0
    rcases sign_cases z.1 q.1 with hs|hs <;> rw [hs] at h₀ <;> omega
  · change p.2 1=q.2 1
    rcases sign_cases z.2 d with hs|hs <;> rw [hs] at h₁ <;> omega
  · change p.2 2=q.2 2
    rcases sign_cases z.2 d with hs|hs <;> rw [hs] at h₂ <;> omega

theorem rowPos_edge (z:Site) (d t:ℤ) (ht:z≠(t,d)) (v:ASEPTwoPin3.X3) (i:Fin 3) :
    pairEdge (rowPos z d t v) (rowPos z d t (ASEPTwoPin3.inc v i)) := by
  refine ⟨rowPos_distinct z d t ht v,rowPos_distinct z d t ht _,?_⟩
  fin_cases i
  · right;constructor
    · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
    · right;constructor
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases z.1 t with hs|hs <;> rw [hs] <;> simp <;> omega
  · right;constructor
    · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
    · left;constructor
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases z.2 d with hs|hs <;> rw [hs] <;> simp <;> omega
  · left;constructor
    · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
    · left;constructor
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
      · simp [rowPos,ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply]
        rcases sign_cases z.2 d with hs|hs <;> rw [hs] <;> simp <;> omega

abbrev RowEdge := ℤ × (Σ _ : ℕ, Σ _ : ASEPTwoPin3.X3, Fin 3)

def rowEdges (T:Finset ℤ) (N:ℕ) : Finset RowEdge := T.product (ASEPTwoPin3.edges N)

def rowEdgeData (z:Site) (d:ℤ) (e:RowEdge) : RoleTriple :=
  movingData (rowPos z d e.1 e.2.2.1) (rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2))

theorem inc3_inj (x:ASEPTwoPin3.X3) : Function.Injective (ASEPTwoPin3.inc x) := by
  intro i j h
  by_contra hn
  have he:=congrFun h i
  simp [ASEPTwoPin3.inc,Pi.add_apply,Pi.single_apply,hn] at he

theorem rowEdgeData_inj (z:Site) (d:ℤ) (T:Finset ℤ) (hT:∀ t∈T,z≠(t,d)) (N:ℕ) :
    Set.InjOn (rowEdgeData z d) ↑(rowEdges T N) := by
  intro e he f hf hh
  have h₁:=congrArg srcNode hh
  have h₂:=congrArg dstNode hh
  simp only [rowEdgeData,movingData_src] at h₁
  have heT:=hT e.1 (Finset.mem_product.mp he).1
  have hfT:=hT f.1 (Finset.mem_product.mp hf).1
  simp only [rowEdgeData,movingData_dst _ _ (rowPos_edge z d e.1 heT _ _),movingData_dst _ _ (rowPos_edge z d f.1 hfT _ _)] at h₂
  have hxyz:=rowPos_inj z d (a₁:=(e.1,e.2.2.1)) (a₂:=(f.1,f.2.2.1)) h₁
  have ht:=congrArg Prod.fst hxyz
  have hx:=congrArg Prod.snd hxyz
  have hit:=rowPos_inj z d (a₁:=(e.1,ASEPTwoPin3.inc e.2.2.1 e.2.2.2)) (a₂:=(f.1,ASEPTwoPin3.inc f.2.2.1 f.2.2.2)) h₂
  have hi:=congrArg Prod.snd hit
  simp only at ht hx hi
  rw [hx] at hi
  have hi' := inc3_inj _ hi
  have hk : ASEPTwoPin3.lev e.2.2.1=e.2.1 := (ASEPTwoPin3.mem_shell _ _).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_product.mp he).2).2).1
  have hl : ASEPTwoPin3.lev f.2.2.1=f.2.1 := (ASEPTwoPin3.mem_shell _ _).mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_product.mp hf).2).2).1
  have hkl:e.2.1=f.2.1:=hk.symm.trans (hx ▸ hl)
  rcases e with ⟨t,k,x,i⟩;rcases f with ⟨s,l,y,j⟩
  simp only at ht hx hi' hkl
  subst_vars;rfl

#print axioms rowPos_distinct
#print axioms rowPos_inj
#print axioms rowPos_edge
#print axioms rowEdgeData_inj
end
end ASEPTwoPin
