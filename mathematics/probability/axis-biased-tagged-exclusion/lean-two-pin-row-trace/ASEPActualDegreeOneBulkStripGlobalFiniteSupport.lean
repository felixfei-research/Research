import ASEPActualDegreeOneBulkSqueezedPairGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneBulkStripGlobalFiniteSupport (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    let E:=actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g
    ‖(∑'j:ℕ,actualDegreeOneStripRaw E j)-E (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)‖^2≤
      1944*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  intro E
  let R:=S.biUnion id
  let N:ℕ:=(∑x∈R,x.1.natAbs)+1
  have hz (a b:Site) (ha:N≤a.1.natAbs):E a b=0:=by
    have haR:a∉R:=by
      intro hh
      have h:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs) (fun _ _=>Nat.zero_le _) hh
      change a.1.natAbs≤∑x∈R,x.1.natAbs at h
      dsimp [N] at ha
      omega
    have hh:({a,b}:Finset Site)∉S:=by
      intro hh
      apply haR
      exact Finset.mem_biUnion.mpr ⟨{a,b},hh,by simp⟩
    unfold E actualDegreeOneBulkEdgeRaising
    rw [hs _ hh,star_zero,zero_mul]
  rw [tsum_eq_sum (s:=Finset.range N) (fun j hj=>by
    have h:N≤j:=by simpa [Finset.mem_range] using hj
    have hl:N≤(actualDegreeOneStripL (j+1)).1.natAbs:=by simp [actualDegreeOneStripL];omega
    have hm:N≤(actualDegreeOneStripM j).1.natAbs:=by simpa [actualDegreeOneStripM] using h
    simp [actualDegreeOneStripRaw,hz _ _ hl,hz _ _ hm])]
  exact actualDegreeOneBulkStripFiniteDual u g S hc hs N hU hG

#print axioms actualDegreeOneBulkStripGlobalFiniteSupport
end
end ASEPTwoPin
