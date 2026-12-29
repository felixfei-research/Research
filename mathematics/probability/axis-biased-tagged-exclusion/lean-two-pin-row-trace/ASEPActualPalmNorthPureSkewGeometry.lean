import ASEPActualPalmPureSkewShortEdge
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualBulkNorthFiniteSupportCycles (E:Site→Site→ℂ) (R:Finset Site)
    (hR:∀a∉R,∀b,E a b=0) (hE:∀a b,E b a= -E a b):
    (∑'a:Site,actualDegreeOneSqueezedEdge E (0,1) a)=
      (∑'a:Site,E a (a+(0,1)))+
      (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
      actualDegreeOneStripEndpoint E-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0):=by
  let N:ℕ:=(∑x∈R,x.1.natAbs)+1
  have hz (a b:Site) (ha:N≤a.1.natAbs):E a b=0:=by
    apply hR a _ b
    intro hh
    have h:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs) (fun _ _=>Nat.zero_le _) hh
    change a.1.natAbs≤∑x∈R,x.1.natAbs at h
    dsimp [N] at ha
    omega
  have hM (j:ℕ) (h:N≤j) (b:Site):E (actualDegreeOneStripM j) b=0:=
    hz _ _ (by simpa [actualDegreeOneStripM] using h)
  have hH (j:ℕ) (h:N≤j) (b:Site):E (actualDegreeOneStripH j) b=0:=
    hz _ _ (by simpa [actualDegreeOneStripH] using h)
  have hL (j:ℕ) (h:N≤j) (b:Site):E (actualDegreeOneStripL j) b=0:=
    hz _ _ (by simpa [actualDegreeOneStripL] using h)
  have hraw:(∑'j:ℕ,actualDegreeOneStripRaw E j)=∑j∈Finset.range N,actualDegreeOneStripRaw E j:=by
    apply tsum_eq_sum
    intro j hj
    have h:N≤j:=by simpa [Finset.mem_range] using hj
    unfold actualDegreeOneStripRaw
    rw [hL _ (by omega),hL _ (by omega),hM _ h,hM _ h];ring
  have hcycle:(∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))=
    ∑j∈Finset.range N,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j):=by
    apply tsum_eq_sum
    intro j hj
    have h:N≤j:=by simpa [Finset.mem_range] using hj
    have h':N≤j+1:=by omega
    unfold actualDegreeOneStripLowerCycle actualDegreeOneStripUpperCycle actualDegreeOneStripPlaquette
    simp only [hL _ h',hM _ h,hM _ h',hH _ h',hH _ h]
    ring
  have he:=actualBulkNorthPairSumDifference E R hR
  rw [hraw] at he
  rw [hcycle]
  have ht:=actualDegreeOneStripFiniteTelescoping E hE N
  rw [hM _ (le_refl N),add_zero] at ht
  linear_combination he+ht

theorem actualPalmNorthPureSkewBulkExact (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site):
    let E:=fun a b=>actualPureSkewConnector ρ a b g B
    (∑'x:Site,actualPalmBulkPureSkew ρ (0,1) x g B)=
      (∑'a:Site,E a (a+(0,1)))+
      (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
      actualDegreeOneStripEndpoint E-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0):=by
  intro E
  let F:=actualPureSkewShortEdge ρ g B
  change (∑'x:Site,actualDegreeOneUnsqueezedEdge E (0,1) x)=_
  rw [←actualDegreeOneSqueezedUnsqueezedSum]
  have h:=actualBulkNorthFiniteSupportCycles F (actualPureSkewShortSupport V B)
    (actualPureSkewShortEdgeOutside ρ V g hG B) (actualPureSkewShortEdgeReverse ρ g B)
  have hs:∀a,actualDegreeOneSqueezedEdge F (0,1) a=actualDegreeOneSqueezedEdge E (0,1) a:=
    actualPureSkewShortEdgeNorth ρ g B
  simp_rw [hs] at h
  have hF:∀a:Site,F a (a+(0,1))=E a (a+(0,1)):=by
    rintro ⟨x,y⟩;simp [F,E,actualPureSkewShortEdge]
  simp_rw [hF] at h
  have hC:∀j:ℕ,actualDegreeOneStripLowerCycle F j+actualDegreeOneStripUpperCycle F j-actualDegreeOneStripPlaquette F j=
      actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j:=by
    intro j
    simp [F,E,actualPureSkewShortEdge,actualDegreeOneStripLowerCycle,actualDegreeOneStripUpperCycle,
      actualDegreeOneStripPlaquette,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]
  simp_rw [hC] at h
  have hEnd:actualDegreeOneStripEndpoint F=actualDegreeOneStripEndpoint E:=by
    norm_num [F,E,actualPureSkewShortEdge,actualDegreeOneStripEndpoint,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]
  have hLast:F (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)=E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0):=by
    norm_num [F,E,actualPureSkewShortEdge,actualDegreeOneStripL,actualDegreeOneStripH]
  rw [hEnd,hLast] at h
  exact h

theorem actualPalmVerticalCylinderSkewDecomposition (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    let E:=fun a b=>actualPureSkewConnector ρ a b g B
    actualPalmDirectionGenerator ρ V .verticalForward g B-actualPalmDirectionGenerator ρ V .verticalReverse g B=
      (∑'a:Site,E a (a+(0,1)))+actualPalmRemovedConnectorAnchor ρ .verticalForward g B+
      (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
      actualDegreeOneStripEndpoint E:=by
  intro E
  rw [←show actualPalmReverseTagKind .verticalForward=.verticalReverse from rfl,actualPalmDirectionPureSkewExact ρ V _ g hG B]
  change (∑'x:Site,actualPalmBulkPureSkew ρ (0,1) x g B)+actualPalmTagPureSkew ρ .verticalForward g B=_
  rw [actualPalmNorthPureSkewBulkExact ρ V g hG B]
  change (∑'a:Site,E a (a+(0,1)))+
    (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-
    actualDegreeOneStripEndpoint E-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+actualPalmTagPureSkew ρ .verticalForward g B=_
  unfold actualPalmRemovedConnectorAnchor
  have ha:squeezeSite (-actualPalmDirection .verticalForward)=actualDegreeOneStripL 0:=by norm_num [actualPalmDirection,squeezeSite,actualDegreeOneStripL]
  have hb:squeezeSite (actualPalmDirection .verticalForward)=actualDegreeOneStripH 0:=by norm_num [actualPalmDirection,squeezeSite,actualDegreeOneStripH]
  rw [ha,hb]
  change _=(∑'a:Site,E a (a+(0,1)))+(actualPalmTagPureSkew ρ .verticalForward g B-E (actualDegreeOneStripL 0) (actualDegreeOneStripH 0))+
      (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-actualDegreeOneStripPlaquette E j))-actualDegreeOneStripEndpoint E
  ring

#print axioms actualPalmVerticalCylinderSkewDecomposition
#print axioms actualBulkNorthFiniteSupportCycles
#print axioms actualPalmNorthPureSkewBulkExact
end
end ASEPTwoPin
