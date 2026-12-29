import ASEPActualDegreeOneBulkHomogeneousPairIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkPhysicalDefectDual (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    ∀v:Site,v=(1,0)∨v=(0,1)→
    ‖actualDegreeOneBulkPhysicalTestPair ρ v u g S-
      (Real.sqrt (ρ*(1-ρ)):ℂ)*actualBulkPhysicalPairing 1 v (actualDegreeOneCloudCoeff u) g‖^2≤
        1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  intro v hv
  have hv0:v≠0:=by rcases hv with rfl|rfl <;> decide
  rw [actualDegreeOneBulkPhysicalTestPairIdentity ρ hρ hρ1 v hv0 u g S hc hs,actualDegreeOneHomogeneousPairIdentity v hv0]
  let E:=actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  change ‖-s*(∑'a:Site,actualDegreeOneSqueezedEdge E v a)-s*(-(∑'a:Site,E a (a+v)))‖^2≤_
  rw [show -s*(∑'a:Site,actualDegreeOneSqueezedEdge E v a)-s*(-(∑'a:Site,E a (a+v)))=
    -s*((∑'a:Site,actualDegreeOneSqueezedEdge E v a)-(∑'a:Site,E a (a+v))) by ring,norm_mul,norm_neg,mul_pow]
  have hscale:‖s‖^2≤1:=by
    have h:=actualBernoulliScaleNormBound ρ hρ hρ1
    change ‖s‖≤1 at h
    nlinarith [norm_nonneg s]
  have h:=actualDegreeOneBulkSqueezedPairDual u g S hc hs hU hG
  dsimp only at h
  have hh:‖((∑'a:Site,actualDegreeOneSqueezedEdge E v a)-(∑'a:Site,E a (a+v)))‖^2≤1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
    rcases hv with rfl|rfl
    · apply h.1.trans
      have hn:0≤(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by positivity
      nlinarith
    · exact h.2
  calc
    _≤1*‖((∑'a:Site,actualDegreeOneSqueezedEdge E v a)-(∑'a:Site,E a (a+v)))‖^2:=mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _≤_:=by simpa using hh

#print axioms actualDegreeOneBulkPhysicalDefectDual
end
end ASEPTwoPin
