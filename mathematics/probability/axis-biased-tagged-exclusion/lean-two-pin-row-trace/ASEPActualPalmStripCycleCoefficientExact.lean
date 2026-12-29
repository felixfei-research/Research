import ASEPActualPalmGlobalStripCycleSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualStripLowerCycleLpCoe (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2) (B:Finset Site):
    actualStripLowerCycleLp ρ hρ hρ1 j g B=
      actualDegreeOneStripLowerCycle (fun a b=>actualPureSkewConnector ρ a b g B) j:=by
  unfold actualStripLowerCycleLp actualTriangleSkewLp actualDegreeOneStripLowerCycle
  simp only [lp.coeFn_add,Pi.add_apply,actualPureSkewConnectorLpCoe]
  ring

theorem actualStripUpperCycleLpCoe (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2) (B:Finset Site):
    actualStripUpperCycleLp ρ hρ hρ1 j g B=
      actualDegreeOneStripUpperCycle (fun a b=>actualPureSkewConnector ρ a b g B) j:=by
  unfold actualStripUpperCycleLp actualTriangleSkewLp actualDegreeOneStripUpperCycle
  simp only [lp.coeFn_add,Pi.add_apply,actualPureSkewConnectorLpCoe]
  ring

theorem actualStripPlaquetteCycleLpCoe (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:ℕ) (g:GlobalCloudL2) (B:Finset Site):
    actualStripPlaquetteCycleLp ρ hρ hρ1 j g B=
      actualDegreeOneStripPlaquette (fun a b=>actualPureSkewConnector ρ a b g B) j:=by
  unfold actualStripPlaquetteCycleLp actualPlaquetteSkewLp actualDegreeOneStripPlaquette
  simp only [lp.coeFn_add,Pi.add_apply,actualPureSkewConnectorLpCoe]

theorem actualStripEndpointCycleLpCoe (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g:GlobalCloudL2) (B:Finset Site):
    actualStripEndpointCycleLp ρ hρ hρ1 g B=
      actualDegreeOneStripEndpoint (fun a b=>actualPureSkewConnector ρ a b g B):=by
  unfold actualStripEndpointCycleLp actualTriangleSkewLp actualDegreeOneStripEndpoint
  simp only [lp.coeFn_add,Pi.add_apply,actualPureSkewConnectorLpCoe]

theorem actualStripCycleCoefficientTailZero (ρ:ℝ) (V W:Finset Site) (g:GlobalCloudL2)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site) (hB:B⊆W) (j:ℕ)
    (hj:(∑x∈V∪W,x.1.natAbs)+1≤j):
    let E:=fun a b=>actualPureSkewConnector ρ a b g B
    actualDegreeOneStripLowerCycle E j=0 ∧ actualDegreeOneStripUpperCycle E j=0 ∧ actualDegreeOneStripPlaquette E j=0:=by
  intro E
  let R:=V∪W
  have hz (x:Site) (hx:j≤x.1.natAbs):x∉V∪B:=by
    intro hm
    have hR:x∈R:=by
      obtain h|h:=Finset.mem_union.mp hm
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hB h)
    have h:=Finset.single_le_sum (f:=fun x:Site=>x.1.natAbs) (fun _ _=>Nat.zero_le _) hR
    change x.1.natAbs≤∑x∈V∪W,x.1.natAbs at h
    omega
  have ha (x y:Site) (hx:j≤x.1.natAbs) (hy:j≤y.1.natAbs):E x y=0:=
    actualPureSkewConnectorOutside ρ V g hG B x y (hz x hx) (hz y hy)
  have hL:j≤(actualDegreeOneStripL (j+1)).1.natAbs:=by simp [actualDegreeOneStripL];omega
  have hM:j≤(actualDegreeOneStripM j).1.natAbs:=by simp [actualDegreeOneStripM]
  have hM':j≤(actualDegreeOneStripM (j+1)).1.natAbs:=by simp [actualDegreeOneStripM];omega
  have hH:j≤(actualDegreeOneStripH j).1.natAbs:=by simp [actualDegreeOneStripH]
  have hH':j≤(actualDegreeOneStripH (j+1)).1.natAbs:=by simp [actualDegreeOneStripH];omega
  simp [actualDegreeOneStripLowerCycle,actualDegreeOneStripUpperCycle,actualDegreeOneStripPlaquette,
    ha _ _ hL hM,ha _ _ hM hM',ha _ _ hM' hL,ha _ _ hM hH',ha _ _ hH' hH,
    ha _ _ hH hM,ha _ _ hM' hH']

theorem actualStripCyclePairCoefficientExact (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (V W:Finset Site) (u g:GlobalCloudL2)
    (hU:∀B,¬B⊆W→u B=0) (hG:∀B,¬B⊆V→g B=0):
    actualStripCyclePair ρ hρ hρ1 u g=
      actualCylinderCoefficientInner u (fun B=>
        let E:=fun a b=>actualPureSkewConnector ρ a b g B
        (∑'j:ℕ,(actualDegreeOneStripLowerCycle E j+actualDegreeOneStripUpperCycle E j-
          actualDegreeOneStripPlaquette E j))-actualDegreeOneStripEndpoint E):=by
  let N:ℕ:=(∑x∈V∪W,x.1.natAbs)+1
  let I:=Finset.range N
  unfold actualStripCyclePair
  simp_rw [actualGlobalCloudInnerExact,actualCylinderCoefficientInnerFiniteLeft W _ _ hU,
    actualStripLowerCycleLpCoe,actualStripUpperCycleLpCoe,actualStripPlaquetteCycleLpCoe,actualStripEndpointCycleLpCoe]
  have htail:∀j∉I,((∑B∈W.powerset,star (u B)*actualDegreeOneStripLowerCycle (fun a b=>actualPureSkewConnector ρ a b g B) j)+
    (∑B∈W.powerset,star (u B)*actualDegreeOneStripUpperCycle (fun a b=>actualPureSkewConnector ρ a b g B) j)-
    (∑B∈W.powerset,star (u B)*actualDegreeOneStripPlaquette (fun a b=>actualPureSkewConnector ρ a b g B) j))=0:=by
    intro j hj
    have hN:N≤j:=by simpa [I,Finset.mem_range] using hj
    have H:∀B∈W.powerset,actualDegreeOneStripLowerCycle (fun a b=>actualPureSkewConnector ρ a b g B) j=0 ∧
      actualDegreeOneStripUpperCycle (fun a b=>actualPureSkewConnector ρ a b g B) j=0 ∧
      actualDegreeOneStripPlaquette (fun a b=>actualPureSkewConnector ρ a b g B) j=0:=
        fun B hB=>actualStripCycleCoefficientTailZero ρ V W g hG B (Finset.mem_powerset.mp hB) j hN
    have h1:(∑B∈W.powerset,star (u B)*actualDegreeOneStripLowerCycle (fun a b=>actualPureSkewConnector ρ a b g B) j)=0:=
      Finset.sum_eq_zero (fun B hB=>by rw [(H B hB).1,mul_zero])
    have h2:(∑B∈W.powerset,star (u B)*actualDegreeOneStripUpperCycle (fun a b=>actualPureSkewConnector ρ a b g B) j)=0:=
      Finset.sum_eq_zero (fun B hB=>by rw [(H B hB).2.1,mul_zero])
    have h3:(∑B∈W.powerset,star (u B)*actualDegreeOneStripPlaquette (fun a b=>actualPureSkewConnector ρ a b g B) j)=0:=
      Finset.sum_eq_zero (fun B hB=>by rw [(H B hB).2.2,mul_zero])
    rw [h1,h2,h3];ring
  rw [tsum_eq_sum (s:=I) htail]
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←mul_add,←mul_sub]
  rw [Finset.sum_comm,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  rw [←Finset.mul_sum,←mul_sub]
  congr 1
  symm
  rw [tsum_eq_sum (s:=I)]
  intro j hj
  have hN:N≤j:=by simpa [I,Finset.mem_range] using hj
  obtain ⟨h1,h2,h3⟩:=actualStripCycleCoefficientTailZero ρ V W g hG B (Finset.mem_powerset.mp hB) j hN
  rw [h1,h2,h3];ring

#print axioms actualStripCyclePairCoefficientExact
end
end ASEPTwoPin
