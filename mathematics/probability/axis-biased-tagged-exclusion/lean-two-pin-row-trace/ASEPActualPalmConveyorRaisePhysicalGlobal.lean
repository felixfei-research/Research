import ASEPActualPalmConveyorRaiseSquaredGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000


theorem actualPalmVerticalConveyorRaisePairExact (u v:GlobalCloudL2):
    actualCylinderCoefficientInner v (actualPalmVerticalConveyorRaise u)=
      actualPalmConveyorRaisePair false (squeezeSite (0,1)) u v-
      actualPalmConveyorRaisePair true (squeezeSite (0,-1)) u v:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  let A:=actualPinCreation (squeezeSite (0,1)) (actualVerticalAnchorConveyorDifference false u)
  let B:=actualPinCreation (squeezeSite (0,-1)) (actualVerticalAnchorConveyorDifference true u)
  have hA:=actualPinCreation_l2 (squeezeSite (0,1)) _ (actualVerticalAnchorConveyorDifferenceL2 false u hu)
  have hB:=actualPinCreation_l2 (squeezeSite (0,-1)) _ (actualVerticalAnchorConveyorDifferenceL2 true u hu)
  change actualCylinderCoefficientInner v (fun C=>A C-B C)=actualCylinderCoefficientInner v A-actualCylinderCoefficientInner v B
  unfold actualCylinderCoefficientInner
  simp_rw [mul_sub]
  exact (actualCountableComplexPairCauchy A v hA hv).1.tsum_sub (actualCountableComplexPairCauchy B v hB hv).1

theorem actualPalmConveyorRaisingSquaredStrong
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    let P:=fun (u v:GlobalCloudL2)=>actualCylinderCoefficientInner v (actualPalmVerticalConveyorRaise u)
    (∀i:ℕ,Summable fun m:ℕ=>‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) atTop (𝓝 0):=by
  intro p hp hb F P
  let a:=squeezeSite (0,1)
  let b:=squeezeSite (0,-1)
  have Hp:=actualPalmConveyorRaiseSquaredGlobalStrong false a χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE
  have Hm:=actualPalmConveyorRaiseSquaredGlobalStrong true b χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE
  let D:=fun (rev:Bool) (a:Site) (i m:ℕ)=>actualPalmConveyorRaisePair rev a (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-actualPalmConveyorRaisePair rev a (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))
  let g:=fun i m=>‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖
  have hP:∀i,Summable (fun m=>‖D false a i m‖):=Hp.1
  have hM:∀i,Summable (fun m=>‖D true b i m‖):=Hm.1
  have tP:Tendsto (fun i=>∑'m,‖D false a i m‖) atTop (𝓝 0):=Hp.2
  have tM:Tendsto (fun i=>∑'m,‖D true b i m‖) atTop (𝓝 0):=Hm.2
  have hle (i m:ℕ):g i m≤‖D false a i m‖+‖D true b i m‖:=by
    calc
      _=‖D false a i m-D true b i m‖:=by
        unfold g P D a b
        rw [actualPalmVerticalConveyorRaisePairExact,actualPalmVerticalConveyorRaisePairExact]
        congr 1
        ring
      _≤_:=norm_sub_le _ _
  have hs (i:ℕ):Summable (g i):=Summable.of_nonneg_of_le (fun m=>norm_nonneg _) (hle i) ((hP i).add (hM i))
  refine ⟨hs,?_⟩
  have hsum (i:ℕ):(∑'m,g i m)≤(∑'m,‖D false a i m‖)+(∑'m,‖D true b i m‖):=by
    rw [←(hP i).tsum_add (hM i)]
    exact (hs i).tsum_le_tsum (hle i) ((hP i).add (hM i))
  have ht:=tP.add tM
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i=>tsum_nonneg fun _=>norm_nonneg _) hsum

theorem actualPalmVerticalConveyorRaiseDegreeZero (u:GlobalCloudL2) (hU:∀B,B.card≠0→u B=0):
    actualPalmVerticalConveyorRaise u=0:=by
  have he (rev:Bool):actualVerticalAnchorConveyorDifference rev u=0:=by
    funext B
    cases rev
    · rw [(actualVerticalAnchorConveyorGeometry u B).1]
      by_cases hB:B.card=0
      · have h:B=∅:=Finset.card_eq_zero.mp hB;subst B;simp [predecessorCloud,tyInvCloud]
      · rw [hU _ (by rwa [predecessorCloud_card,tyInvCloud_card]),hU _ (by rwa [tyInvCloud_card]),sub_zero];rfl
    · rw [(actualVerticalAnchorConveyorGeometry u B).2]
      by_cases hB:B.card=0
      · have h:B=∅:=Finset.card_eq_zero.mp hB;subst B;simp [successorCloud,tyCloud]
      · rw [hU _ (by simpa [tyCloud_card,successorCloud] using hB),hU _ (by rwa [tyCloud_card]),sub_zero];rfl
  unfold actualPalmVerticalConveyorRaise
  simp_rw [he]
  funext B
  simp [actualPinCreation]

#print axioms actualPalmConveyorRaisingSquaredStrong
#print axioms actualPalmVerticalConveyorRaiseDegreeZero
end
end ASEPTwoPin
