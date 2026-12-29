import ASEPActualPalmOrdinaryRaiseSquaredGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualOrdinaryPinRaiseSquaredGlobalStrongSameOrNeighbor (a b anchor:Site) (hab:a=b∨neighbor a b) (j:Fin 2) (rev:Bool) (ρ:ℝ) (hρ:ρ<1)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ anchor (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let k:Fin 2→ℤ:=if rev then Pi.single j 1 else -(Pi.single j 1)
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    (∀i:ℕ,Summable fun m:ℕ=>‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) atTop (𝓝 0):=by
  rcases hab with rfl|hab
  · simp [actualOrdinaryPinDeltaPairSame,summable_zero]
  · exact actualOrdinaryPinRaiseSquaredGlobalStrong a b anchor hab j rev ρ hρ χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE hW

theorem actualPalmAxisOrdinaryRaiseSquaredGlobalStrong (anchor:Site) (j:Fin 2) (ρ:ℝ) (hρ:ρ<1)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:∀ rev:Bool,(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ anchor (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    let P:=fun (u v:GlobalCloudL2)=>actualCylinderCoefficientInner v (actualPalmAxisAnchorOrdinaryDifference (0,0) j u)
    (∀i:ℕ,Summable fun m:ℕ=>‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) atTop (𝓝 0):=by
  intro p hp hb F P
  let a:=squeezeSite (actualPalmDirection (actualPalmAxisForward j))
  let b:=squeezeSite (-actualPalmDirection (actualPalmAxisForward j))
  obtain ⟨ha,hb0⟩:=actualPalmOrdinaryAnchorNeighbor j
  have Hp:=actualOrdinaryPinRaiseSquaredGlobalStrongSameOrNeighbor a (0,0) anchor ha j true ρ hρ χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE (hW true)
  have Hm:=actualOrdinaryPinRaiseSquaredGlobalStrongSameOrNeighbor b (0,0) anchor hb0 j false ρ hρ χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE (hW false)
  let D:=fun (a:Site) (k:Fin 2→ℤ) (i m:ℕ)=>actualOrdinaryPinDeltaPair a (0,0) k (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-actualOrdinaryPinDeltaPair a (0,0) k (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))
  let g:=fun i m=>‖P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖
  have hP:∀i,Summable (fun m=>‖D a (Pi.single j 1) i m‖):=Hp.1
  have hM:∀i,Summable (fun m=>‖D b (-(Pi.single j 1)) i m‖):=Hm.1
  have tP:Tendsto (fun i=>∑'m,‖D a (Pi.single j 1) i m‖) atTop (𝓝 0):=Hp.2
  have tM:Tendsto (fun i=>∑'m,‖D b (-(Pi.single j 1)) i m‖) atTop (𝓝 0):=Hm.2
  have hle (i m:ℕ):g i m≤‖D a (Pi.single j 1) i m‖+‖D b (-(Pi.single j 1)) i m‖:=by
    calc
      _=‖D a (Pi.single j 1) i m-D b (-(Pi.single j 1)) i m‖:=by
        unfold g P D a b
        rw [actualPalmAxisOrdinaryRaisePairExact,actualPalmAxisOrdinaryRaisePairExact]
        congr 1
        ring
      _≤_:=norm_sub_le _ _
  have hs (i:ℕ):Summable (g i):=Summable.of_nonneg_of_le (fun m=>norm_nonneg _) (hle i) ((hP i).add (hM i))
  refine ⟨hs,?_⟩
  have hsum (i:ℕ):(∑'m,g i m)≤(∑'m,‖D a (Pi.single j 1) i m‖)+(∑'m,‖D b (-(Pi.single j 1)) i m‖):=by
    rw [←(hP i).tsum_add (hM i)]
    exact (hs i).tsum_le_tsum (hle i) ((hP i).add (hM i))
  have ht:=tP.add tM
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i=>tsum_nonneg fun _=>norm_nonneg _) hsum

#print axioms actualPalmAxisOrdinaryRaiseSquaredGlobalStrong
end
end ASEPTwoPin
