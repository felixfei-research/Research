import ASEPActualBulkPhysicalAbsoluteMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualBulkAnchoredTerm (n:ℕ) (v:Site) (f g:Finset Site→ℂ)
    (a:ActualBulkChildPair n v × (Fin 2→ℤ)):ℂ:=
  star (g (jointShiftCloud a.2 a.1.val))*
    (f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0))))

def actualBulkAbsoluteTerm (n:ℕ) (v:Site) (f g:Finset Site→ℂ)
    (b:ActualBulkAbsolutePair n v):ℂ:=
  star (g b.2.val)*(f (b.2.val.erase (jointShiftSite b.1 v))-f (b.2.val.erase (jointShiftSite b.1 (0,0))))

theorem actualBulkAnchoredTermAbsSummable (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤):
    Summable fun a=>‖actualBulkAnchoredTerm n v f g a‖:=by
  have hterm:∀a:ActualBulkChildPair n v × (Fin 2→ℤ),ENNReal.ofReal (‖actualBulkAnchoredTerm n v f g a‖)≤
    ENNReal.ofReal (‖g (jointShiftCloud a.2 a.1.val)‖^2)+ENNReal.ofReal
      (‖f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))‖^2):=by
    intro a
    rw [actualBulkAnchoredTerm,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖g (jointShiftCloud a.2 a.1.val)‖-‖f (jointShiftCloud a.2 (a.1.val.erase v))-f (jointShiftCloud a.2 (a.1.val.erase (0,0)))‖)])
  have hgM:homogeneousSqMass (n+1) g≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hfin:(∑'a:ActualBulkChildPair n v × (Fin 2→ℤ),ENNReal.ofReal (‖actualBulkAnchoredTerm n v f g a‖))≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hgM)
      (actualBulkAbsoluteChildMass n v g hg),ne_top_of_le_ne_top hE (actualBulkAbsoluteParentMass n v hv hvN f)⟩
  let q:ActualBulkChildPair n v × (Fin 2→ℤ)→NNReal:=fun a=>‖actualBulkAnchoredTerm n v f g a‖₊
  have hq:Summable q:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp_rw [ENNReal.coe_nnreal_eq];exact hfin)
  exact NNReal.summable_coe.mpr hq

theorem actualBulkPhysicalAbsolutePairing (n:ℕ) (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (f g:Finset Site→ℂ) (hg:Summable fun X=>‖g X‖^2) (hE:complexExchangeEnergy n f≠⊤):
    actualBulkPhysicalPairing n v f g=∑' b:ActualBulkAbsolutePair n v,actualBulkAbsoluteTerm n v f g b:=by
  have hs:Summable (actualBulkAnchoredTerm n v f g):=Summable.of_norm (actualBulkAnchoredTermAbsSummable n v hv hvN f g hg hE)
  unfold actualBulkPhysicalPairing
  change (∑' B:ActualBulkChildPair n v,∑' p:Fin 2→ℤ,actualBulkAnchoredTerm n v f g (B,p))=_
  rw [←hs.tsum_prod]
  trans ∑' a:ActualBulkChildPair n v × (Fin 2→ℤ),actualBulkAbsoluteTerm n v f g (actualBulkAbsolutePairEquiv n v a)
  · exact tsum_congr (fun a=>(actualBulkAbsolutePair_term n v f g a).symm)
  · exact (actualBulkAbsolutePairEquiv n v).tsum_eq _

#print axioms actualBulkAnchoredTermAbsSummable
#print axioms actualBulkPhysicalAbsolutePairing
end
end ASEPTwoPin
