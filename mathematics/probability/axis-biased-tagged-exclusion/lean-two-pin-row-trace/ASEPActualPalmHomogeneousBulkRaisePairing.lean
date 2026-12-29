import ASEPActualPalmHomogeneousBulkRaiseExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev actualBulkChildFirstPair (n:ℕ) (v:Site):=
  Σ B:{B:Finset Site // B.card=n+1},{a:Site // a∈B.val ∧ a+v∈B.val}

theorem actualJointShiftSiteIndexAdd (p:Fin 2→ℤ) (v:Site):
    jointShiftSite p v=jointIndexEquiv p+v:=by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> simp [jointShiftSite,jointIndexEquiv,verticalShiftSite,horizontalShiftSite,add_comm]

def actualBulkAbsoluteChildFirstEquiv (n:ℕ) (v:Site):
    ActualBulkAbsolutePair n v≃actualBulkChildFirstPair n v where
  toFun Q:=⟨⟨Q.2.val,Q.2.property.1⟩,⟨jointIndexEquiv Q.1,by
    rcases Q with ⟨p,⟨B,hB⟩⟩
    have h0:=hB.2.1;have h1:=hB.2.2
    change jointIndexEquiv p∈B ∧ jointIndexEquiv p+v∈B
    rw [actualJointShiftSiteIndexAdd] at h0 h1
    change jointIndexEquiv p+(0:Site)∈B at h0
    exact ⟨by simpa using h0,h1⟩⟩⟩
  invFun Q:=⟨jointIndexEquiv.symm Q.2.val,⟨Q.1.val,Q.1.property,by
    rw [actualJointShiftSiteIndexAdd,Equiv.apply_symm_apply]
    change Q.2.val+(0:Site)∈Q.1.val
    simpa using Q.2.property.1,by
    rw [actualJointShiftSiteIndexAdd,Equiv.apply_symm_apply];exact Q.2.property.2⟩⟩
  left_inv Q:=by
    apply Sigma.ext
    · exact Equiv.symm_apply_apply _ _
    · apply (Subtype.heq_iff_coe_eq (fun B=>by
        change (B.card=n+1 ∧ jointShiftSite (jointIndexEquiv.symm (jointIndexEquiv Q.1)) (0,0)∈B ∧ jointShiftSite (jointIndexEquiv.symm (jointIndexEquiv Q.1)) v∈B) ↔ (B.card=n+1 ∧ jointShiftSite Q.1 (0,0)∈B ∧ jointShiftSite Q.1 v∈B)
        rw [Equiv.symm_apply_apply])).mpr
      rfl
  right_inv Q:=by
    rcases Q with ⟨B,a⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      exact Equiv.apply_symm_apply _ _

theorem actualBulkAbsoluteChildFirstTerm (n:ℕ) (v:Site) (f g:Finset Site→ℂ)
    (Q:ActualBulkAbsolutePair n v):
    actualBulkAbsoluteTerm n v f g Q=
      star (g (actualBulkAbsoluteChildFirstEquiv n v Q).1.val)*
        actualHomogeneousBulkDoublePin v f (actualBulkAbsoluteChildFirstEquiv n v Q).1.val (actualBulkAbsoluteChildFirstEquiv n v Q).2.val:=by
  unfold actualBulkAbsoluteTerm actualHomogeneousBulkDoublePin
  change star (g Q.2.val)*(f (Q.2.val.erase (jointShiftSite Q.1 v))-f (Q.2.val.erase (jointShiftSite Q.1 (0,0))))=
    star (g Q.2.val)*(if jointIndexEquiv Q.1∈Q.2.val ∧ jointIndexEquiv Q.1+v∈Q.2.val then
      f (Q.2.val.erase (jointIndexEquiv Q.1+v))-f (Q.2.val.erase (jointIndexEquiv Q.1)) else 0)
  rcases Q with ⟨p,⟨B,hB⟩⟩
  change star (g B)*(f (B.erase (jointShiftSite p v))-f (B.erase (jointShiftSite p (0,0))))=star (g B)*(if jointIndexEquiv p∈B ∧ jointIndexEquiv p+v∈B then f (B.erase (jointIndexEquiv p+v))-f (B.erase (jointIndexEquiv p)) else 0)
  have h0:jointShiftSite p (0,0)=jointIndexEquiv p:=by rw [actualJointShiftSiteIndexAdd];change _+(0:Site)=_;simp
  have h1:=hB.2.1;have h2:=hB.2.2
  rw [h0] at h1
  rw [actualJointShiftSiteIndexAdd] at h2
  rw [h0,actualJointShiftSiteIndexAdd,if_pos ⟨h1,h2⟩]

theorem actualBulkPhysicalPairingChildFirst (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤)
    (hG:∀B,B.card≠n+1→g B=0):
    actualBulkPhysicalPairing n v f g=∑'B:Finset Site,star (g B)*(∑a∈B,actualHomogeneousBulkDoublePin v f B a):=by
  let F:=fun Q:actualBulkChildFirstPair n v=>star (g Q.1.val)*actualHomogeneousBulkDoublePin v f Q.1.val Q.2.val
  have hs:Summable (actualBulkAbsoluteTerm n v f g):=by
    apply (actualBulkAbsolutePairEquiv n v).summable_iff.mp
    have hh:=Summable.of_norm (actualBulkAnchoredTermAbsSummable n v hv hvN f g hg hE)
    have h:∀a,actualBulkAbsoluteTerm n v f g (actualBulkAbsolutePairEquiv n v a)=actualBulkAnchoredTerm n v f g a:=
      actualBulkAbsolutePair_term n v f g
    change Summable (fun a=>actualBulkAbsoluteTerm n v f g (actualBulkAbsolutePairEquiv n v a))
    exact hh.congr (fun a=>(h a).symm)
  have hF:Summable F:=by
    apply (actualBulkAbsoluteChildFirstEquiv n v).summable_iff.mp
    change Summable (fun a=>F (actualBulkAbsoluteChildFirstEquiv n v a))
    exact hs.congr (fun a=>actualBulkAbsoluteChildFirstTerm n v f g a)
  rw [actualBulkPhysicalAbsolutePairing n v hv hvN f g hg hE]
  trans ∑'Q:actualBulkChildFirstPair n v,F Q
  · rw [←(actualBulkAbsoluteChildFirstEquiv n v).tsum_eq F]
    exact tsum_congr (actualBulkAbsoluteChildFirstTerm n v f g)
  rw [hF.tsum_sigma]
  have hsum:∀B:{B:Finset Site // B.card=n+1},(∑'a:{a:Site // a∈B.val ∧ a+v∈B.val},F ⟨B,a⟩)=
      star (g B.val)*(∑a∈B.val,actualHomogeneousBulkDoublePin v f B.val a):=by
    intro B
    change (∑'a:{a:Site // a∈B.val ∧ a+v∈B.val},star (g B.val)*actualHomogeneousBulkDoublePin v f B.val a.val)=_
    rw [tsum_mul_left]
    have he:(∑'a:{a:Site // a∈B.val ∧ a+v∈B.val},actualHomogeneousBulkDoublePin v f B.val a.val)=
      ∑'a:Site,actualHomogeneousBulkDoublePin v f B.val a:=by
      trans ∑'a:Site,({a:Site | a∈B.val ∧ a+v∈B.val}:Set Site).indicator (actualHomogeneousBulkDoublePin v f B.val) a
      · exact _root_.tsum_subtype {a:Site | a∈B.val ∧ a+v∈B.val} (actualHomogeneousBulkDoublePin v f B.val)
      · apply tsum_congr;intro a
        unfold Set.indicator actualHomogeneousBulkDoublePin
        simp only [Set.mem_setOf_eq]
        split_ifs <;> rfl
    rw [he,actualHomogeneousDoublePinSiteTsum]
  simp_rw [hsum]
  trans ∑'B:Finset Site,({B:Finset Site | B.card=n+1}:Set (Finset Site)).indicator (fun B=>star (g B)*(∑a∈B,actualHomogeneousBulkDoublePin v f B a)) B
  · exact _root_.tsum_subtype {B:Finset Site | B.card=n+1} (fun B=>star (g B)*(∑a∈B,actualHomogeneousBulkDoublePin v f B a))
  · apply tsum_congr
    intro B
    unfold Set.indicator
    simp only [Set.mem_setOf_eq]
    split_ifs with h
    · rfl
    · rw [hG B h,star_zero,zero_mul]

theorem actualHomogeneousBulkRaisePhysicalPair (ρ:ℝ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v) (n:ℕ)
    (f g:Finset Site→ℂ) (hf:∀B,B.card≠n→f B=0) (hG:∀B,B.card≠n+1→g B=0)
    (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤):
    actualCylinderCoefficientInner g (fun B=>∑'a:Site,actualPureSkewConnector ρ a (a+v) f B)=
      2*(Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing n v f g:=by
  rw [actualBulkPhysicalPairingChildFirst n v hv hvN f g hg hE hG]
  unfold actualCylinderCoefficientInner
  rw [←tsum_mul_left]
  apply tsum_congr;intro B
  change star (g B)*(∑'a:Site,actualPureSkewConnector ρ a (a+v) f B)=_
  by_cases hB:B.card=n+1
  · rw [actualHomogeneousBulkRaiseExact ρ v hv n f hf B hB]
    ring
  · rw [hG B hB,star_zero,zero_mul,zero_mul,mul_zero]

#print axioms actualHomogeneousBulkRaisePhysicalPair
#print axioms actualBulkPhysicalPairingChildFirst
end
end ASEPTwoPin
