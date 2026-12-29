import ASEPActualDegreeOneBulkStripEndpointBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkStripFiniteDual (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0) (N:ℕ)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    let E:=actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g
    ‖(∑j∈Finset.range N,actualDegreeOneStripRaw E j)-E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)‖^2≤
      1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  intro E
  let A:=∑j∈Finset.range N,actualDegreeOneStripLowerCycle E j
  let B:=∑j∈Finset.range N,actualDegreeOneStripUpperCycle E j
  let C:=∑j∈Finset.range N,actualDegreeOneStripPlaquette E j
  let D:=E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)
  let F:=E (actualDegreeOneStripM 0) (actualDegreeOneStripH 0)
  let G:=E (actualDegreeOneStripM N) (actualDegreeOneStripH N)
  let EU:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let EG:=(complexExchangeEnergy 2 g).toReal
  have h:=actualDegreeOneStripFiniteTelescoping E (actualDegreeOneBulkEdgeRaisingReverse _ _) N
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  have hE:E (actualDegreeOneStripH 0) (actualDegreeOneStripL 0)= -E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0):=
    actualDegreeOneBulkEdgeRaisingReverse _ _ _ _
  unfold actualDegreeOneStripEndpoint at h
  rw [hE] at h
  rw [h]
  have hr:A+B-C-(D+F+-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0))-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+G=A+B-C-D-F+G:=by ring
  change ‖A+B-C-(D+F+-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0))-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+G‖^2≤_
  rw [hr]
  have ha:‖A‖^2≤90*EU*EG:=actualDegreeOneStripLowerTriangleEnergy (Finset.range N) u g hU hG
  have hb:‖B‖^2≤90*EU*EG:=actualDegreeOneStripUpperTriangleEnergy (Finset.range N) u g hU hG
  have hcc:‖C‖^2≤108*EU*EG:=actualDegreeOneStripPlaquetteEnergy (Finset.range N) u g hU hG
  have hd:‖D‖^2≤12*EU*EG:=by
    have hd:=actualStripPairEdgeSquared u g S hc hs (actualDegreeOneStripL 0) (actualDegreeOneStripM 0) (by decide) hU hG 1 (by norm_num)
      (by simpa using actualStripSingleGradient u (actualDegreeOneStripM 0) (actualDegreeOneStripL 0) (by norm_num [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]) hU)
    simpa using hd
  have hf:‖F‖^2≤12*EU*EG:=by
    have hf:=actualStripPairEdgeSquared u g S hc hs (actualDegreeOneStripM 0) (actualDegreeOneStripH 0) (by decide) hU hG 1 (by norm_num)
      (by simpa using actualStripSingleGradient u (actualDegreeOneStripH 0) (actualDegreeOneStripM 0) (by norm_num [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]) hU)
    simpa using hf
  have hg:‖G‖^2≤12*EU*EG:=by
    have hg:=actualStripPairEdgeSquared u g S hc hs (actualDegreeOneStripM N) (actualDegreeOneStripH N)
      (by simp [actualDegreeOneStripM,actualDegreeOneStripH]) hU hG 1 (by norm_num)
      (by simpa using actualStripSingleGradient u (actualDegreeOneStripH N) (actualDegreeOneStripM N) (by simp [neighbor,actualDegreeOneStripH,actualDegreeOneStripM]) hU)
    simpa using hg
  have ht:‖A+B-C-D-F+G‖≤‖A‖+‖B‖+‖C‖+‖D‖+‖F‖+‖G‖:=by
    exact (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)) _)) _)
  have ht2:‖A+B-C-D-F+G‖^2≤(‖A‖+‖B‖+‖C‖+‖D‖+‖F‖+‖G‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  change _≤1944*EU*EG
  nlinarith [sq_nonneg (‖A‖-‖B‖),sq_nonneg (‖A‖-‖C‖),sq_nonneg (‖A‖-‖D‖),sq_nonneg (‖A‖-‖F‖),sq_nonneg (‖A‖-‖G‖),
    sq_nonneg (‖B‖-‖C‖),sq_nonneg (‖B‖-‖D‖),sq_nonneg (‖B‖-‖F‖),sq_nonneg (‖B‖-‖G‖),sq_nonneg (‖C‖-‖D‖),
    sq_nonneg (‖C‖-‖F‖),sq_nonneg (‖C‖-‖G‖),sq_nonneg (‖D‖-‖F‖),sq_nonneg (‖D‖-‖G‖),sq_nonneg (‖F‖-‖G‖)]

#print axioms actualDegreeOneBulkStripFiniteDual
end
end ASEPTwoPin
