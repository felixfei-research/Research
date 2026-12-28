import ASEPActualTwoPinWeightedCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def freeTwoPinTorusSplit (m:ℕ):FreeTupleTorus (m+2)≃ᵐ FreeTupleTorus m×(UnitTorus2×UnitTorus2):=
  (freePinTorusSplit (m+1)).trans
    (((freePinTorusSplit m).prodCongr (MeasurableEquiv.refl UnitTorus2)).trans MeasurableEquiv.prodAssoc)

theorem freeTwoPinTorusSplit_MP (m:ℕ):
    MeasurePreserving (freeTwoPinTorusSplit m) (volume:Measure (FreeTupleTorus (m+2)))
      ((volume:Measure (FreeTupleTorus m)).prod ((volume:Measure UnitTorus2).prod volume)):=by
  unfold freeTwoPinTorusSplit
  exact (measurePreserving_prodAssoc (volume:Measure (FreeTupleTorus m)) (volume:Measure UnitTorus2) volume).comp
    (((freePinTorusSplit_MP m).prod (MeasurePreserving.id (volume:Measure UnitTorus2))).comp (freePinTorusSplit_MP (m+1)))

theorem freeTwoPinTorusSplit_symm (m:ℕ) (z:FreeTupleTorus m) (q r:UnitTorus2):
    (freeTwoPinTorusSplit m).symm (z,(q,r))=freePinJoin (freePinJoin z q) r:=by
  unfold freeTwoPinTorusSplit
  change (freePinTorusSplit (m+1)).symm ((freePinTorusSplit m).symm (z,q),r)=_
  rw [freePinTorusSplit_symm,freePinTorusSplit_symm]

def twoPinProductSpectrum {m:ℕ} (v:FreeTupleL2 (m+2)) (w:FreeTupleTorus m×(UnitTorus2×UnitTorus2)):ℂ:=
  v ((freeTwoPinTorusSplit m).symm w)

theorem twoPinProductSpectrum_memLp {m:ℕ} (v:FreeTupleL2 (m+2)):
    MemLp (twoPinProductSpectrum v) 2 ((volume:Measure (FreeTupleTorus m)).prod ((volume:Measure UnitTorus2).prod volume)):=
  (Lp.memLp v).comp_measurePreserving (MeasurePreserving.symm (freeTwoPinTorusSplit m) (freeTwoPinTorusSplit_MP m))

def freeTwoPinJoin {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ):FreeTupleIndex (m+2)→ℤ:=
  freePinJoin (freePinJoin p k) l

theorem freeTwoPinJoin_neg {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ):-(freeTwoPinJoin p k l)=freeTwoPinJoin (-p) (-k) (-l):=by
  unfold freeTwoPinJoin
  rw [freePinJoin_neg,freePinJoin_neg]

theorem freeTwoPinJoin_symbol {m:ℕ} (z:FreeTupleTorus m) (q r:UnitTorus2):
    freeTupleSymbol ((freeTwoPinTorusSplit m).symm (z,(q,r)))=freeTupleSymbol z+scalarTorusSymbol q+scalarTorusSymbol r:=by
  rw [freeTwoPinTorusSplit_symm,freePinJoin_symbol,freePinJoin_symbol]

theorem freeTwoPinJoin_total {m:ℕ} (z:FreeTupleTorus m) (q r:UnitTorus2):
    freeTotalMomentum ((freeTwoPinTorusSplit m).symm (z,(q,r)))=freeTotalMomentum z+q+r:=by
  rw [freeTwoPinTorusSplit_symm,freePinJoin_total,freePinJoin_total]

theorem freeTwoPinJoin_character {m:ℕ} (p:FreeTupleIndex m→ℤ) (k l:Fin 2→ℤ)
    (z:FreeTupleTorus m) (q r:UnitTorus2):
    mFourier (freeTwoPinJoin p k l) ((freeTwoPinTorusSplit m).symm (z,(q,r)))=
      mFourier p z*mFourier k q*mFourier l r:=by
  rw [freeTwoPinTorusSplit_symm,freeTwoPinJoin,freePinJoin_character,freePinJoin_character]

#print axioms freeTwoPinTorusSplit_MP
#print axioms freeTwoPinJoin_symbol
#print axioms freeTwoPinJoin_total
#print axioms freeTwoPinJoin_character
end
end ASEPTwoPin
