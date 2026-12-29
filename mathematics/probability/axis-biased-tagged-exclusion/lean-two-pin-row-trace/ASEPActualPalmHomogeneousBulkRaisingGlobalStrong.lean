import ASEPActualPalmRemovedRaisingGlobalStrong
import ASEPActualPalmHomogeneousBulkRaiseCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmHomogeneousBulkRaisingGlobalStrong (ρ:ℝ) (S:Finset Site) (w:Site→ℂ)
    (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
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
    let P:=fun (u g:GlobalCloudL2)=>actualBulkPureRaisingWeightedPair ρ S w u g
    ActualCutoffNormVanishing (fun i m=>P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))):=by
  intro p hp hb F P
  let f:=fun i m=>P (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      P (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))
  let E:=∑'n,complexExchangeEnergy n (u n)
  let K:=ENNReal.ofReal ‖2*(Real.sqrt (ρ*(1-ρ)):ℂ)‖*(∑v∈S,ENNReal.ofReal (‖w v‖))*E
  have hK:K≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top))) hE
  let B:=Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*(M1+2*M2)
  have hB:0≤B:=by unfold B;positivity
  have hbound (i:ℕ):(∑'m,ENNReal.ofReal (‖f i m‖))≤K*ENNReal.ofReal (B/((i+1:ℕ):ℝ)):=by
    have H:=actualBulkPureRaisingSquaredCutoffBound ρ χ1 χ2 hm1 hm2 M1 M2 γ c C ((i+1:ℕ):ℝ) (by positivity) hM1 hM2 hγ hγ1 hc hC hb1 hb2 hLip1 hLip2 (fun n=>(u n:Finset Site→ℂ)) (fun n=>actualReferenceVecL2 (u n)) hU hE S w hS
    have he:∀n,(F i n (u n):Finset Site→ℂ)=actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u n) (actualReferenceVecL2 (u n)):=by
      intro n;rfl
    have he2:∀n,(F i n (F i n (u n)):Finset Site→ℂ)=actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n)
      (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u n) (actualReferenceVecL2 (u n)))
      (actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (u n) (actualReferenceVecL2 (u n))) :=by
      intro n;rfl
    unfold f P
    simp_rw [he2]
    apply H.trans_eq
    unfold K E B
    rw [←mul_div_assoc]
    ring
  have hs (i:ℕ):(∑'m,ENNReal.ofReal (‖f i m‖))≠⊤:=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (hbound i)
  have hsum (i:ℕ):Summable fun m=>‖f i m‖:=by
    have h:=ENNReal.summable_toReal (hs i)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  refine ⟨hsum,?_⟩
  have hre (i:ℕ):(∑'m,‖f i m‖)≤K.toReal*(B/((i+1:ℕ):ℝ)):=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) (hbound i)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>norm_nonneg _) (hsum i),ENNReal.toReal_ofReal (tsum_nonneg fun _=>norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at H
    exact H
  have ht:Tendsto (fun i:ℕ=>B/((i+1:ℕ):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht':Tendsto (fun i:ℕ=>K.toReal*(B/((i+1:ℕ):ℝ))) atTop (𝓝 0):=by simpa using tendsto_const_nhds.mul ht (a:=K.toReal)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun i=>tsum_nonneg fun _=>norm_nonneg _) hre

#print axioms actualPalmHomogeneousBulkRaisingGlobalStrong
end
end ASEPTwoPin
