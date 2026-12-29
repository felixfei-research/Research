import ASEPActualPalmDirectedPreservingRowExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

def actualDirectionalPreserveTerm (v:Site) (f:Finset Site→ℂ) (B:Finset Site) (a:Site):ℂ:=
  if a∈B ∧ a+v∉B then f (swapSet a (a+v) B) else 0

theorem actualDirectionalPreserveTermSummable (v:Site) (f:Finset Site→ℂ) (B:Finset Site):
    Summable (actualDirectionalPreserveTerm v f B):=by
  apply summable_of_ne_finset_zero (s:=B)
  intro a ha;simp [actualDirectionalPreserveTerm,ha]

theorem actualDirectionalPreserveTermTsum (v:Site) (f:Finset Site→ℂ) (B:Finset Site):
    (∑'a,actualDirectionalPreserveTerm v f B a)=∑a∈actualDirectionalActiveCloud v B,f (swapSet a (a+v) B):=by
  rw [tsum_eq_sum (s:=actualDirectionalActiveCloud v B)]
  · apply Finset.sum_congr rfl;intro a ha
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp ha
    simp [actualDirectionalPreserveTerm,h1,h2]
  · intro a ha
    unfold actualDirectionalPreserveTerm
    rw [if_neg (fun h=>ha (Finset.mem_filter.mpr h))]

theorem actualFlatBulkPreservingLocal (ρ:ℝ) (v:Site) (n:ℕ) (f:Finset Site→ℂ)
    (hF:∀B,B.card≠n→f B=0) (B:Finset Site) (hB:B.card=n) (a:Site):
    actualPureSkewConnector ρ a (a+v) f B=
      (2*(ρ:ℂ)-1)*(actualDirectionalPreserveTerm (-v) f B (a+v)-actualDirectionalPreserveTerm v f B a):=by
  rw [actualPureSkewConnectorHomogeneousPreserve ρ a (a+v) n f hF B hB]
  unfold actualCloudPermutation
  rw [Equiv.symm_swap]
  change _*( (if a+v∈B then f (swapSet a (a+v) B) else 0)-
    (if a∈B then f (swapSet a (a+v) B) else 0))=_
  unfold actualDirectionalPreserveTerm
  rw [add_neg_cancel_right]
  rw [swapSet_symm (a+v) a B]
  by_cases ha:a∈B <;> by_cases hb:a+v∈B <;> simp [ha,hb]

theorem actualSignedTsumTranslatedDifference (v:Site) (F G:Site→ℂ) (c:ℂ)
    (hF:Summable F) (hG:Summable G):
    (∑'a:Site,c*(F (a+v)-G a))=c*((∑'a:Site,F a)-(∑'a:Site,G a)):=by
  have hF2:Summable (fun a:Site=>F (a+v)):=(Equiv.addRight v).summable_iff.mpr hF
  have he:(∑'a:Site,F (a+v))=∑'a:Site,F a:=(Equiv.addRight v).tsum_eq F
  rw [tsum_mul_left,hF2.tsum_sub hG,he]

theorem actualFlatBulkPreservingKernelExact (ρ:ℝ) (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ)
    (f:Finset Site→ℂ) (hF:∀B,B.card≠n→f B=0) (B:Finset Site) (hB:B.card=n):
    (∑'a:Site,actualPureSkewConnector ρ a (a+v) f B)=
      -(2*(ρ:ℂ)-1)*actualDirectedPreserveKernel v n f B:=by
  calc
    _=(∑'a:Site,(2*(ρ:ℂ)-1)*(actualDirectionalPreserveTerm (-v) f B (a+v)-actualDirectionalPreserveTerm v f B a)):=
      tsum_congr (actualFlatBulkPreservingLocal ρ v n f hF B hB)
    _=(2*(ρ:ℂ)-1)*((∑'a,actualDirectionalPreserveTerm (-v) f B a)-(∑'a,actualDirectionalPreserveTerm v f B a)):=
      actualSignedTsumTranslatedDifference v _ _ _ (actualDirectionalPreserveTermSummable (-v) f B) (actualDirectionalPreserveTermSummable v f B)
    _=-(2*(ρ:ℂ)-1)*actualDirectedPreserveKernel v n f B:=by
      simp only [actualDirectionalPreserveTermTsum]
      rw [actualDirectedPreserveKernelRow v hv hv0 n f B hB]
      simp only [sub_eq_add_neg]
      ring

theorem actualFlatBulkPreservingPairKernel (ρ:ℝ) (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ)
    (f g:GlobalCloudL2) (hF:∀B,B.card≠n→f B=0) (hG:∀B,B.card≠n→g B=0):
    actualHomogeneousPureBulkPair ρ v g f=
      -(2*(ρ:ℂ)-1)*actualCylinderCoefficientInner g (actualDirectedPreserveKernel v n f):=by
  unfold actualHomogeneousPureBulkPair actualCylinderCoefficientInner
  rw [←tsum_mul_left]
  apply tsum_congr;intro B
  by_cases hB:B.card=n
  · dsimp only;rw [actualFlatBulkPreservingKernelExact ρ v hv hv0 n f hF B hB]
    ring
  · simp [hG B hB]

#print axioms actualFlatBulkPreservingKernelExact
#print axioms actualFlatBulkPreservingPairKernel
end
end ASEPTwoPin
