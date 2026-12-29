import ASEPActualPalmPureSkewConnector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualHomogeneousBulkDoublePin (v:Site) (f:Finset Site→ℂ) (B:Finset Site) (a:Site):ℂ:=
  if a∈B ∧ a+v∈B then f (B.erase (a+v))-f (B.erase a) else 0

theorem actualHomogeneousBulkDoublePinExact (v:Site) (hv:v≠0) (f:Finset Site→ℂ) (B:Finset Site) (a:Site):
    actualPinCreation (a+v) (actualPinNumberCoeff a f) B-actualPinCreation a (actualPinNumberCoeff (a+v) f) B=
      actualHomogeneousBulkDoublePin v f B a:=by
  have h:a≠a+v:=fun h=>hv (add_left_cancel (show a+v=a+0 by simpa using h.symm))
  unfold actualPinCreation actualPinNumberCoeff actualHomogeneousBulkDoublePin
  by_cases ha:a∈B <;> by_cases hb:a+v∈B <;> simp [ha,hb,Finset.mem_erase,h,h.symm]

theorem actualHomogeneousTransportTsum (v:Site) (F D:Site→ℂ) (c:ℂ)
    (hF:Summable F) (hD:Summable D):
    (∑'a:Site,c*(F a-F (a+v)+2*D a))=2*c*(∑'a:Site,D a):=by
  have hF':Summable (fun a:Site=>F (a+v)):=(Equiv.addRight v).summable_iff.mpr hF
  have heq:(∑'a:Site,F (a+v))=∑'a:Site,F a:=(Equiv.addRight v).tsum_eq F
  rw [tsum_mul_left,(hF.sub hF').tsum_add (hD.mul_left 2),hF.tsum_sub hF',tsum_mul_left,heq,sub_self,zero_add]
  ring

theorem actualHomogeneousBulkRaisePointwise (ρ:ℝ) (v:Site) (hv:v≠0) (n:ℕ)
    (f:Finset Site→ℂ) (hf:∀B,B.card≠n→f B=0) (B:Finset Site) (hB:B.card=n+1) (a:Site):
    actualPureSkewConnector ρ a (a+v) f B=(Real.sqrt (ρ*(1-ρ)):ℂ)*
      (actualPinCreation a f B-actualPinCreation (a+v) f B+2*actualHomogeneousBulkDoublePin v f B a):=by
  have hh:a≠a+v:=fun h=>hv (add_left_cancel (show a+v=a+0 by simpa using h.symm))
  have H:=actualPureSkewConnectorHomogeneousRaise ρ a (a+v) hh n f hf B hB
  exact H.trans (congrArg (fun z:ℂ=>(Real.sqrt (ρ*(1-ρ)):ℂ)*(actualPinCreation a f B-actualPinCreation (a+v) f B+2*z))
    (actualHomogeneousBulkDoublePinExact v hv f B a))

theorem actualPinCreationSiteSummable (f:Finset Site→ℂ) (B:Finset Site):
    Summable (fun a:Site=>actualPinCreation a f B):=by
  apply summable_of_ne_finset_zero (s:=B)
  intro a ha
  unfold actualPinCreation
  rw [if_neg ha]

theorem actualHomogeneousDoublePinSiteSummable (v:Site) (f:Finset Site→ℂ) (B:Finset Site):
    Summable (actualHomogeneousBulkDoublePin v f B):=by
  apply summable_of_ne_finset_zero (s:=B)
  intro a ha
  unfold actualHomogeneousBulkDoublePin
  rw [if_neg (fun hh=>ha hh.1)]

theorem actualHomogeneousDoublePinSiteTsum (v:Site) (f:Finset Site→ℂ) (B:Finset Site):
    (∑'a:Site,actualHomogeneousBulkDoublePin v f B a)=∑a∈B,actualHomogeneousBulkDoublePin v f B a:=by
  apply tsum_eq_sum
  intro a ha
  unfold actualHomogeneousBulkDoublePin
  rw [if_neg (fun hh=>ha hh.1)]

theorem actualHomogeneousBulkRaiseExact (ρ:ℝ) (v:Site) (hv:v≠0) (n:ℕ)
    (f:Finset Site→ℂ) (hf:∀B,B.card≠n→f B=0) (B:Finset Site) (hB:B.card=n+1):
    (∑'a:Site,actualPureSkewConnector ρ a (a+v) f B)=
      2*(Real.sqrt (ρ*(1-ρ)):ℂ)*∑a∈B,actualHomogeneousBulkDoublePin v f B a:=by
  calc
    _=∑'a:Site,(Real.sqrt (ρ*(1-ρ)):ℂ)*(actualPinCreation a f B-actualPinCreation (a+v) f B+2*actualHomogeneousBulkDoublePin v f B a):=
      tsum_congr (actualHomogeneousBulkRaisePointwise ρ v hv n f hf B hB)
    _=2*(Real.sqrt (ρ*(1-ρ)):ℂ)*(∑'a:Site,actualHomogeneousBulkDoublePin v f B a):=
      actualHomogeneousTransportTsum v (fun a=>actualPinCreation a f B) (actualHomogeneousBulkDoublePin v f B) _
        (actualPinCreationSiteSummable f B) (actualHomogeneousDoublePinSiteSummable v f B)
    _=_:=congrArg (fun z:ℂ=>2*(Real.sqrt (ρ*(1-ρ)):ℂ)*z) (actualHomogeneousDoublePinSiteTsum v f B)

#print axioms actualHomogeneousBulkRaiseExact
end
end ASEPTwoPin
