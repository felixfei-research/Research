import ASEPActualFiberPairGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualFiberPairTerm (n:ℕ) (f:Finset Site→ℂ) (v:Site) (B:Finset Site):ℝ≥0∞:=by
  classical exact if v≠(0,0)∧B.card=n∧(0,0)∈B∧v∈B then ENNReal.ofReal (‖f B‖^2) else 0

def actualFiberPairSq (n:ℕ) (f:Finset Site→ℂ) (v:Site):ℝ≥0∞:=∑' B,actualFiberPairTerm n f v B

theorem actualFiberPairMass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (∑' v:Site,actualFiberPairSq n f v)=((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f:=by
  classical
  unfold actualFiberPairSq
  rw [←ENNReal.tsum_prod (f:=actualFiberPairTerm n f)]
  let F:Site×Finset Site→ℝ≥0∞:=fun p=>actualFiberPairTerm n f p.1 p.2
  let S:Set (Site×Finset Site):={q|q.1≠(0,0)∧q.2.card=n∧(0,0)∈q.2∧q.1∈q.2}
  have hs:Function.support F⊆S:=by
    intro p hp
    by_contra H
    change ¬(p.1≠(0,0)∧p.2.card=n∧(0,0)∈p.2∧p.1∈p.2) at H
    exact hp (by change actualFiberPairTerm n f p.1 p.2=0;unfold actualFiberPairTerm;rw [if_neg H])
  change (∑' p,F p)=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' a:ActualAnchoredPair n,F a.val)=_
  rw [←(actualAnchorPairEquiv n hn).tsum_eq (fun a:ActualAnchoredPair n=>F a.val)]
  have he:∀ a:ActualFiberOrderedPair n,F (actualAnchorPairEquiv n hn a).val=ENNReal.ofReal (‖f a.1.val.val.val‖^2):=by
    intro a
    unfold F actualFiberPairTerm
    rw [if_pos (actualAnchorPairEquiv n hn a).property]
    change ENNReal.ofReal (‖f (jointShiftCloud (-jointIndex a.2.val.1.1 a.2.val.1.2) a.1.val.val.val)‖^2)=_
    rw [hf,norm_mul,hc,one_mul]
  simp_rw [he]
  rw [ENNReal.tsum_sigma (f:=fun (A:JointDegreeRep n) (_:{pq:Site×Site//pq.1∈A.val.val.val∧pq.2∈A.val.val.val∧pq.1≠pq.2})=>ENNReal.ofReal (‖f A.val.val.val‖^2))]
  unfold actualFiberMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro A
  letI : Fintype {pq:Site×Site//pq.1∈A.val.val.val∧pq.2∈A.val.val.val∧pq.1≠pq.2}:=
    Fintype.ofFinset A.val.val.val.offDiag (fun _=>Finset.mem_offDiag)
  have hcard:Fintype.card {pq:Site×Site//pq.1∈A.val.val.val∧pq.2∈A.val.val.val∧pq.1≠pq.2}=n*(n-1):=by
    have h:=Fintype.card_ofFinset A.val.val.val.offDiag (fun _=>Finset.mem_offDiag)
    change Fintype.card {pq:Site×Site//pq.1∈A.val.val.val∧pq.2∈A.val.val.val∧pq.1≠pq.2}=A.val.val.val.offDiag.card at h
    rw [h,Finset.offDiag_card,A.val.property,Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]

theorem actualFiberPairSq_le_mass (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1) (v:Site):
    actualFiberPairSq n f v≤((n*(n-1):ℕ):ℝ≥0∞)*actualFiberMass n f:=by
  rw [←actualFiberPairMass n hn χ f hf hc]
  exact ENNReal.le_tsum v

#print axioms actualFiberPairMass
end
end ASEPTwoPin
