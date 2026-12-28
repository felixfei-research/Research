import ASEPActualBulkPhysicalPairGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualBulkAbsoluteChildMass (n:ℕ) (v:Site) (g:Finset Site→ℂ)
    (hg:Summable fun X=>‖g X‖^2):
    (∑' a:ActualBulkChildPair n v × (Fin 2→ℤ),ENNReal.ofReal (‖g (jointShiftCloud a.2 a.1.val)‖^2))≤
      ((n+1:ℕ):ℝ≥0∞)*homogeneousSqMass (n+1) g:=by
  let F:Site×Finset Site→ℝ≥0∞:=fun a=>if a.2.card=n+1∧a.1∈a.2 then ENNReal.ofReal (‖g a.2‖^2) else 0
  let I:ActualBulkChildPair n v × (Fin 2→ℤ)→Site×Finset Site:=fun a=>(jointShiftSite a.2 (0,0),jointShiftCloud a.2 a.1.val)
  have hi:Function.Injective I:=by
    intro a b h
    have h0:=congrArg (fun z:Site×Finset Site=>z.1.1) h
    have h1:=congrArg (fun z:Site×Finset Site=>z.1.2) h
    change 0+a.2 0=0+b.2 0 at h0
    change 0+a.2 1=0+b.2 1 at h1
    have hp:a.2=b.2:=by
      funext i;fin_cases i
      · simpa using h0
      · simpa using h1
    have he:=congrArg Prod.snd h
    change jointShiftCloud a.2 a.1.val=jointShiftCloud b.2 b.1.val at he
    rw [←hp] at he
    have ha:=congrArg (jointShiftCloud (-a.2)) he
    simp only [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero'] at ha
    exact Prod.ext (Subtype.ext ha) hp
  have he:∀a,F (I a)=ENNReal.ofReal (‖g (jointShiftCloud a.2 a.1.val)‖^2):=by
    intro a
    unfold F I
    rw [if_pos ⟨(jointShiftCloud_card _ _).trans a.1.property.1,
      (jointShiftCloud_mem _ _ _).2 ⟨(0,0),a.1.property.2.1,rfl⟩⟩]
  simp_rw [←he]
  apply (ENNReal.tsum_comp_le_tsum_of_injective hi F).trans
  rw [ENNReal.tsum_prod (f:=fun x B=>F (x,B))]
  have hm:=actualOnePinMarginalMass (n+1) g hg
  unfold scalarSquareMass at hm
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _) 2,actualOnePinNorm (n+1) g hg] at hm
  simpa [F] using hm.le

theorem actualBulkAbsoluteParentMass (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v) (f:Finset Site→ℂ):
    (∑' a:ActualBulkChildPair n v × (Fin 2→ℤ),ENNReal.ofReal
      (‖f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))‖^2))≤
      complexExchangeEnergy n f:=by
  let I:ActualBulkChildPair n v × (Fin 2→ℤ)→MarkedEdge:=fun a=>jointMarkedShift a.2 (actualBulkParentMarked n v a.1).val
  have hi:Function.Injective I:=by
    intro a b h
    have h' : (actualBulkParentMarked n v a.1,a.2)=(actualBulkParentMarked n v b.1,b.2) := actualJointMarkedOrbitEquiv.symm.injective h
    exact Prod.ext (actualBulkParentMarked_inj n v (congrArg Prod.fst h')) (congrArg (fun q:JointMarkedBase×(Fin 2→ℤ)=>q.2) h')
  have hterm:∀a,fullMarkedMass n f (I a)=ENNReal.ofReal
      (‖f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))‖^2):=by
    intro a
    have hc:(a.1.val.erase v).card=n:=by rw [Finset.card_erase_of_mem a.1.property.2.2,a.1.property.1,Nat.add_sub_cancel]
    unfold I fullMarkedMass
    rw [if_pos ((fullJointMarkedCondition n (actualBulkParentMarked n v a.1).val a.2).2 ⟨hvN,hc⟩)]
    unfold markedNorm jointMarkedShift actualBulkParentMarked
    rw [←jointShiftCloud_swap,actualBulkParentSwap n v hv a.1]
  simp_rw [←hterm]
  exact (ENNReal.tsum_comp_le_tsum_of_injective hi _).trans (by
    classical
    unfold fullMarkedMass complexExchangeEnergy markedNorm
    exact le_rfl)

#print axioms actualBulkAbsoluteChildMass
#print axioms actualBulkAbsoluteParentMass
end
end ASEPTwoPin
