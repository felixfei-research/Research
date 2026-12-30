import ASEP1DOrderPositions
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem scanStart_ge_nat (η:ℤ→Bool) (n:ℕ):(n:ℤ)≤scanStart η n:=by
  induction n with
  | zero=>simp [scanStart]
  | succ n ih=>rw [scanStart_succ];omega
theorem orderPosition_positive_bound (η:ℤ→Bool) (n:ℕ):(n:ℤ)≤orderPosition η n:=scanStart_ge_nat η n
theorem orderPosition_negative_bound (η:ℤ→Bool) (n:ℕ):orderPosition η (Int.negSucc n)≤Int.negSucc n:=by
  change -scanStart (reflectConfig η) (n+1)≤Int.negSucc n
  have H:=scanStart_ge_nat (reflectConfig η) (n+1)
  omega
theorem orderPosition_interval_cover (η:ℤ→Bool) (x:ℤ):
    ∃j:ℤ,orderPosition η j≤x∧x<orderPosition η (j+1):=by
  let l:ℤ:=Int.negSucc x.natAbs
  let r:ℤ:=(x.natAbs+1:ℕ)
  have hl:l≤x:=by unfold l;omega
  have hr:x<r:=by unfold r;omega
  have hL:orderPosition η l≤x:=(orderPosition_negative_bound η x.natAbs).trans hl
  have hR:x<orderPosition η r:=hr.trans_le (orderPosition_positive_bound η (x.natAbs+1))
  let T:Finset ℤ:=(Finset.Icc l r).filter fun i=>orderPosition η i≤x
  have hT:T.Nonempty:=⟨l,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hl.trans hr.le⟩,hL⟩⟩
  let j:=T.max' hT
  have hj:=Finset.max'_mem T hT
  obtain ⟨hjI,hjX⟩:=Finset.mem_filter.mp hj
  have hjI':l≤j∧j≤r:=Finset.mem_Icc.mp hjI
  change orderPosition η j≤x at hjX
  have hjr:j<r:=by
    refine lt_of_le_of_ne hjI'.2 ?_
    intro he
    rw [he] at hjX;exact not_le.mpr hR hjX
  refine ⟨j,hjX,lt_of_not_ge ?_⟩
  intro hn
  have hm:j+1∈T:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩
  have H:=Finset.le_max' T (j+1) hm
  change j+1≤j at H
  omega
theorem orderPosition_enumerates (η:ℤ→Bool) (hR:∀k:ℤ,∃x≥k,η x=true) (hL:∀k:ℤ,∃x≤k,η x=true) (x:ℤ):
    palmOccupation η x=true↔∃!j:ℤ,orderPosition η j=x:=by
  constructor
  · intro hx
    obtain ⟨j,hj,hxj⟩:=orderPosition_interval_cover η x
    have he:orderPosition η j=x:=by
      by_contra hn
      rw [orderPosition_between_vacant η hR hL j x (lt_of_le_of_ne hj hn) hxj] at hx
      contradiction
    exact ⟨j,he,fun k hk=>(orderPosition_strictMono η).injective (hk.trans he.symm)⟩
  · rintro ⟨j,hj,_⟩
    rw [←hj]
    exact orderPosition_occupied η hR hL j
#print axioms scanStart_ge_nat
#print axioms orderPosition_positive_bound
#print axioms orderPosition_negative_bound
#print axioms orderPosition_interval_cover
#print axioms orderPosition_enumerates
end
end ASEP1D
