import ASEPActualPalmNonStripRaisingPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualPalmNonStripRaisingGlobalStrong (ρ:ℝ) (hρ:ρ<1) (rates:Fin 4→ℝ) (anchor:Site)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (lam T q α:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:∀j:Fin 2,∀rev:Bool,(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ anchor (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let v:=actualPalmTaggedVelocity rates
    let r:=fun n=>√(C*actualVacancyCutoffDelta γ c (n+1))
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (r (k+1)) (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (r (k+1)) hlam (ht (k+1)) v (u (k+1))
    (∑'k:ℕ,A k)≠⊤→(∑'k:ℕ,Z k)≠⊤→
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    ActualCutoffNormVanishing (fun i m=>actualPalmNonStripRaisingPair ρ rates (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      actualPalmNonStripRaisingPair ρ rates (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))) :=by
  intro v r x t w ht A Z hA hZ p hp hb F
  let D:=fun (P:GlobalCloudL2→GlobalCloudL2→ℂ) (i m:ℕ)=>P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
    P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))
  let P:=fun (u g:GlobalCloudL2)=>actualBulkPureRaisingWeightedPair ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight rates) u g
  let Q:=actualRemovedRaisingPair ρ rates
  have hP:ActualCutoffNormVanishing (D P):=actualPalmHomogeneousBulkRaisingGlobalStrong ρ actualPalmBulkForwardSites (actualPalmBulkForwardWeight rates)
    actualPalmBulkForwardNeighbors χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC u hU hE
  have hQ:ActualCutoffNormVanishing (D Q):=actualPalmRemovedRaisingGlobalStrong ρ hρ rates anchor χ1 χ2 h1 h2 hm1 hm2 hz1 hz2 hb1 hb2 M1 M2 γ c C hM1 hM2 hLip1 hLip2 hγ hγ1 hc hC lam T q α hlam hT hα hα1 u hU hE hW hA hZ
  have h:=actualCutoffNormVanishingAdd _ _ (actualCutoffNormVanishingScale (ρ:ℂ) _ hP) hQ
  apply actualCutoffNormVanishingOfEq _ _ _ h
  intro i m
  unfold actualPalmNonStripRaisingPair P Q D
  ring

#print axioms actualPalmNonStripRaisingGlobalStrong
end
end ASEPTwoPin
