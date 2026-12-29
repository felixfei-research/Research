import ASEPActualPalmClosedGeneratorRowFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmConstructedGeneratorRowExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (f v:GlobalCloudL2)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t f) v (Ici 0) 0) (B:Finset Site):
    v B=actualPalmGlobalGeneratorRow ρ p f B:=by
  let S:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  have h: (f,v)∈(actualPalmCylinderGraph ρ p).topologicalClosure:=by
    rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p S]
    exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous (f,v)).mpr hv
  exact actualPalmGeneratorClosedGraphRowExact ρ hρ hρ1 p hp hpos (f,v) h B

theorem actualDegreeOneGlobalBulkRaisingRow (ρ:ℝ) (z:Site) (u:JointOrbitSeq) (B:Finset Site) (hB:B.card=2):
    actualPalmGlobalBulkRow ρ z (actualDegreeOneCloudCoeff u) B=actualDegreeOneBulkPhysicalRow ρ z u B:=by
  unfold actualPalmGlobalBulkRow actualDegreeOneBulkPhysicalRow
  simp_rw [actualDegreeOneBulkRemainderDegreeTwo ρ z _ u B hB]
  have hz (x:Site):actualDegreeOneCloudCoeff u (insert x B)=0:=by
    unfold actualDegreeOneCloudCoeff
    rw [dif_neg]
    have h:=Finset.card_le_card (Finset.subset_insert x B)
    omega
  simp [hz]

theorem actualDegreeOneClosedGeneratorRaisingPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u:JointOrbitSeq) (v:GlobalCloudL2)
    (hv:HasDerivWithinAt (fun t=>(actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos).P t (actualDegreeOneCloudLp u)) v (Ici 0) 0)
    (g:GlobalCloudL2) (S:Finset (Finset Site)) (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0):
    inner ℂ g v=∑i:Fin 4,(p i:ℂ)*(actualDegreeOneBulkPhysicalTestPair ρ (actualPalmDirection (actualNearestTagKind i)) u g S+
      actualDegreeOneTagRaisingPair ρ (actualNearestTagKind i) u g):=by
  rw [lp.inner_eq_tsum,tsum_eq_sum (s:=S) (fun B hB=>by rw [hs B hB];simp)]
  simp only [RCLike.inner_apply]
  calc
    _=∑B∈S,star (g B)*(∑i:Fin 4,(p i:ℂ)*(actualDegreeOneBulkPhysicalRow ρ (actualPalmDirection (actualNearestTagKind i)) u B+
      actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) (actualDegreeOneCloudCoeff u) B)):=by
      apply Finset.sum_congr rfl;intro B hB
      rw [actualPalmConstructedGeneratorRowExact ρ hρ hρ1 p hp hpos _ v hv B]
      unfold actualPalmGlobalGeneratorRow
      rw [mul_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      change (p i:ℂ)*(actualPalmGlobalBulkRow ρ (actualPalmDirection (actualNearestTagKind i)) (actualDegreeOneCloudCoeff u) B+
        actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) (actualDegreeOneCloudCoeff u) B)=_
      rw [actualDegreeOneGlobalBulkRaisingRow ρ _ u B (hc B hB)]
    _=∑i:Fin 4,(p i:ℂ)*(∑B∈S,star (g B)*(actualDegreeOneBulkPhysicalRow ρ (actualPalmDirection (actualNearestTagKind i)) u B+
        actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) (actualDegreeOneCloudCoeff u) B)):=by
      simp_rw [Finset.mul_sum,mul_left_comm (star (g _))];rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      unfold actualDegreeOneBulkPhysicalTestPair actualDegreeOneTagRaisingPair
      rw [tsum_eq_sum (s:=S) (f:=fun B=>star (g B)*actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) (actualDegreeOneCloudCoeff u) B) (fun B hB=>by dsimp only;rw [hs B hB,star_zero,zero_mul])]
      simp_rw [mul_add,Finset.sum_add_distrib]
      ring

#print axioms actualPalmConstructedGeneratorRowExact
#print axioms actualDegreeOneGlobalBulkRaisingRow
#print axioms actualDegreeOneClosedGeneratorRaisingPair
end
end ASEPTwoPin
