import ASEPActualPalmFiniteGradeSeminorm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

def actualDiagonalTranslateLp (k:Fin 2→ℤ) (u:GlobalCloudL2):GlobalCloudL2:=actualCloudPermutationLp (jointSiteShiftEquiv k) u

theorem actualDiagonalTranslateLpCoe (k:Fin 2→ℤ) (u:GlobalCloudL2) (B:Finset Site):
    actualDiagonalTranslateLp k u B=u (jointShiftCloud (-k) B):=by
  change actualCloudPermutation (jointSiteShiftEquiv k) u B=_
  rw [←actualJointSiteShiftSymmNeg k,←actualDiagonalCloudTranslatePermutation]
  rfl

theorem actualBulkPhysicalCommonTranslation (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (k:Fin 2→ℤ) (u g:GlobalCloudL2):
    actualBulkPhysicalPairing n v (actualDiagonalTranslateLp k u) g=
      actualBulkPhysicalPairing n v u (actualDiagonalTranslateLp (-k) g):=by
  unfold actualBulkPhysicalPairing
  apply tsum_congr
  intro B
  let F:=fun p:Fin 2→ℤ=>star (g (jointShiftCloud p B.val))*
      (u (jointShiftCloud (p-k) (B.val.erase v))-u (jointShiftCloud (p-k) (B.val.erase (0,0))))
  change (∑'p:Fin 2→ℤ,star (g (jointShiftCloud p B.val))*
     (actualDiagonalTranslateLp k u (jointShiftCloud p (B.val.erase v))-actualDiagonalTranslateLp k u (jointShiftCloud p (B.val.erase (0,0)))))=_
  simp_rw [actualDiagonalTranslateLpCoe,jointShiftCloud_add,←sub_eq_add_neg]
  change (∑'p:Fin 2→ℤ,F p)=_
  rw [←(Equiv.addRight k).tsum_eq F]
  apply tsum_congr
  intro p
  unfold F
  change star (g (jointShiftCloud (p+k) B.val))*(u (jointShiftCloud ((p+k)-k) (B.val.erase v))-u (jointShiftCloud ((p+k)-k) (B.val.erase (0,0))))=star (g (jointShiftCloud (p- -k) B.val))*(u (jointShiftCloud p (B.val.erase v))-u (jointShiftCloud p (B.val.erase (0,0))))
  simp

theorem actualBulkPhysicalPairMassEnergyBound (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (u g:GlobalCloudL2):
    ENNReal.ofReal (‖actualBulkPhysicalPairing n v u g‖^2)≤
      (n+1:ℕ)*ENNReal.ofReal (‖g‖^2)*complexExchangeEnergy n u:=by
  let U:=fun a:ActualBulkSampleIndex n v=>actualBulkParentSampleCoeff n v a u
  let G:=fun a:ActualBulkSampleIndex n v=>actualBulkChildSampleCoeff n v a g
  have hU: (∑'a,ENNReal.ofReal (‖U a‖^2))≤complexExchangeEnergy n u:=actualBulkAbsoluteParentMass n v hv hvN u
  have hG: (∑'a,ENNReal.ofReal (‖G a‖^2))≤(n+1:ℕ)*ENNReal.ofReal (‖g‖^2):=by
    exact (actualBulkAbsoluteChildMass n v g (actualReferenceVecL2 g)).trans (mul_le_mul_left' (actualHomogeneousMassLeNorm _ _) _)
  have hu:=actualSquareSummableOfENNReal U (ne_top_of_le_ne_top (actualPalmReferenceEnergyFinite n u) hU)
  have hg:=actualSquareSummableOfENNReal G (ne_top_of_le_ne_top (by finiteness) hG)
  have h:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy U G hu hg).2
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hu] at h
  rw [actualBulkPhysicalPairInnerExact n v hv hvN,lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]
  change ENNReal.ofReal (‖∑'a,U a*star (G a)‖^2)≤_
  rw [show (∑'a,U a*star (G a))=(∑'a,star (G a)*U a) by apply tsum_congr;intro a;ring]
  exact h.trans (mul_le_mul' hG hU)

#print axioms actualDiagonalTranslateLpCoe
#print axioms actualBulkPhysicalCommonTranslation
#print axioms actualBulkPhysicalPairMassEnergyBound
end
end ASEPTwoPin
