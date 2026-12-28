import ASEPActualParentFreeSymbolGap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def freePinIndexSplit (m:ℕ):FreeTupleIndex (m+1)≃FreeTupleIndex m⊕Fin 2:=
  (Equiv.prodCongr (finSumFinEquiv (m:=m) (n:=1)).symm (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib (Fin m) (Fin 1) (Fin 2)).trans
     (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd (Fin 2) (Fin 1))))

def freePinIndexSplitParent (m:ℕ) (i:FreeTupleIndex m):
    (freePinIndexSplit m).symm (Sum.inl i)=(Fin.castAdd 1 i.1,i.2):=by
  simp [freePinIndexSplit,Equiv.sumProdDistrib,Prod.map,finSumFinEquiv_apply_left]
def freePinIndexSplitNew (m:ℕ) (j:Fin 2):
    (freePinIndexSplit m).symm (Sum.inr j)=(Fin.last m,j):=by
  simp [freePinIndexSplit,Equiv.sumProdDistrib,finSumFinEquiv_apply_right]
  congr

def freePinTorusSplit (m:ℕ):FreeTupleTorus (m+1)≃ᵐ (FreeTupleTorus m×UnitTorus2):=
  (MeasurableEquiv.piCongrLeft (fun _:FreeTupleIndex m⊕Fin 2=>UnitAddCircle) (freePinIndexSplit m)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:FreeTupleIndex m⊕Fin 2=>UnitAddCircle))

theorem freePinTorusSplit_MP (m:ℕ):MeasurePreserving (freePinTorusSplit m)
    (volume:Measure (FreeTupleTorus (m+1))) ((volume:Measure (FreeTupleTorus m)).prod (volume:Measure UnitTorus2)):=by
  unfold freePinTorusSplit
  rw [volume_pi,volume_pi,volume_pi]
  exact (measurePreserving_sumPiEquivProdPi (fun _:FreeTupleIndex m⊕Fin 2=>(volume:Measure UnitAddCircle))).comp
    (measurePreserving_piCongrLeft (fun _:FreeTupleIndex m⊕Fin 2=>(volume:Measure UnitAddCircle)) (freePinIndexSplit m))

def freePinJoin {m:ℕ} {A:Type*} (p:FreeTupleIndex m→A) (q:Fin 2→A):FreeTupleIndex (m+1)→A:=
  fun i=>Sum.elim p q (freePinIndexSplit m i)

theorem freePinJoin_parent {m:ℕ} {A:Type*} (p:FreeTupleIndex m→A) (q:Fin 2→A) (i:FreeTupleIndex m):
    freePinJoin p q (Fin.castAdd 1 i.1,i.2)=p i:=by
  unfold freePinJoin
  rw [←freePinIndexSplitParent m i,Equiv.apply_symm_apply]
  rfl
theorem freePinJoin_new {m:ℕ} {A:Type*} (p:FreeTupleIndex m→A) (q:Fin 2→A) (j:Fin 2):
    freePinJoin p q (Fin.last m,j)=q j:=by
  unfold freePinJoin
  rw [←freePinIndexSplitNew m j,Equiv.apply_symm_apply]
  rfl

theorem freePinTorusSplit_symm (m:ℕ) (p:FreeTupleTorus m) (q:UnitTorus2):
    (freePinTorusSplit m).symm (p,q)=freePinJoin p q:=by
  funext ij
  unfold freePinTorusSplit freePinJoin
  rfl

theorem freePinJoin_character {m:ℕ} (p:FreeTupleIndex m→ℤ) (k:Fin 2→ℤ) (z:FreeTupleTorus m) (q:UnitTorus2):
    mFourier (freePinJoin p k) (freePinJoin z q)=mFourier p z*mFourier k q:=by
  unfold mFourier
  simp only [ContinuousMap.coe_mk]
  rw [←(freePinIndexSplit m).symm.prod_comp]
  simp [freePinJoin, Fintype.prod_sum_type]

theorem freePinJoin_symbol {m:ℕ} (p:FreeTupleTorus m) (q:UnitTorus2):
    freeTupleSymbol (freePinJoin p q)=freeTupleSymbol p+scalarTorusSymbol q:=by
  unfold freeTupleSymbol
  rw [←(freePinIndexSplit m).symm.sum_comp]
  simp [freePinJoin,Fintype.sum_sum_type]
  unfold scalarTorusSymbol
  have h0:jointIndex 1 0=Pi.single (0:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  have h1:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  rw [h0,h1,mFourier_single,mFourier_single,fourier_one,fourier_one]

theorem freePinJoin_total {m:ℕ} (p:FreeTupleTorus m) (q:UnitTorus2):
    freeTotalMomentum (freePinJoin p q)=freeTotalMomentum p+q:=by
  funext j
  unfold freeTotalMomentum
  change (∑ i:Fin (m+1),freePinJoin p q (i,j))=(∑ i:Fin m,p (i,j))+q j
  rw [Fin.sum_univ_castSucc]
  have hp:∀ i:Fin m,freePinJoin p q (i.castSucc,j)=p (i,j):=fun i=>freePinJoin_parent p q (i,j)
  simp_rw [hp,freePinJoin_new]

#print axioms freePinTorusSplit_MP
#print axioms freePinJoin_character
#print axioms freePinJoin_symbol
#print axioms freePinJoin_total
end
end ASEPTwoPin
