import ASEPActualPalmMeanConveyorCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 3000000

theorem actualPackedCutoffLpSub (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (u v:GlobalCloudL2):
    actualPackedCutoffLp p hp hb (u-v)=actualPackedCutoffLp p hp hb u-actualPackedCutoffLp p hp hb v:=by
  apply lp.ext;funext B
  rw [lp.coeFn_sub,actualPackedCutoffLpCoe]
  change _=actualPackedCutoffLp p hp hb u B-actualPackedCutoffLp p hp hb v B
  rw [actualPackedCutoffLpCoe,actualPackedCutoffLpCoe]
  have h:=actualDegreeBoundedCutoff_sub B.card (p B.card) (hp _) (hb _) u v (actualReferenceVecL2 u) (actualReferenceVecL2 v)
  simpa only [lp.coeFn_sub] using congrFun h B

theorem actualPalmGraphWholeReferenceEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualGlobalReferenceExchangeEnergy f.1.1=ENNReal.ofReal (‖actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy f‖^2):=by
  rw [←actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy f,actualGlobalReferenceExchangeEnergyRaw]
  unfold actualPalmCommonGraphE
  simp_rw [actualCloudDegreeLpRestrictionEnergy]

theorem actualPalmStripCompletedUniformCutoff (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (F:ℕ→ℕ→UnitTorus2→ℝ) (hF:∀i n,Measurable (F i n)) (hFb:∀i n z,0≤F i n z∧F i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>F i n z) atTop (𝓝 1))
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r)):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,
      |(actualStripCyclePair ρ hρ.le hρ1.le (actualPackedCutoffLp (F i) (hF i) (hFb i) (f j).1.1) (f j).1.1).re|≤ε:=by
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
  let E:=actualGlobalReferenceExchangeEnergy
  let Q:=fun i=>actualPackedCutoffLp (F i) (hF i) (hFb i)
  have hE (a:(actualPalmCylinderGraph ρ p).topologicalClosure):E a.1.1=ENNReal.ofReal (‖G a‖^2):=actualPalmGraphWholeReferenceEnergy ρ hρ hρ1 p hp hpos hx hy a
  have hfin (a:(actualPalmCylinderGraph ρ p).topologicalClosure):E a.1.1≠⊤:=by rw [hE];finiteness
  have hQ (i:ℕ) (a:GlobalCloudL2):E (Q i a)≤E a:=actualPackedCutoffLpReferenceEnergy _ _ _ a
  have hGnorm (j:ℕ):√(E (f j).1.1).toReal=‖G (f j)‖:=by rw [hE,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr 1 zero_lt_one
  let B:=1+‖r‖
  have hB:0<B:=by unfold B;positivity
  have hBj (j:ℕ) (hj:m≤j):√(E (f j).1.1).toReal≤B:=by
    rw [hGnorm]
    have hh:‖G (f j)-r‖<1:=hm j hj
    unfold B;linarith [show ‖G (f j)‖≤‖G (f j)-r‖+‖r‖ by simpa using norm_add_le (G (f j)-r) r]
  let K:ℝ:=324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4
  have hK:0≤K:=by unfold K;positivity
  intro ε hε
  let δ:=ε/(10*(K+1)*(B+1))
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨n,hn⟩:=Metric.tendsto_atTop.mp hr (δ/2) (by positivity)
  let a:=f (max m n)
  have hda (j:ℕ) (hj:max m n≤j):E ((f j).1.1-a.1.1)≤ENNReal.ofReal (δ^2):=by
    change E ((f j-a).1.1)≤_
    rw [hE,map_sub]
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) hδ.le).2
    have h1:‖G (f j)-r‖<δ/2:=hn j ((le_max_right _ _).trans hj)
    have h2:‖G a-r‖<δ/2:=hn (max m n) (le_max_right _ _)
    rw [show G (f j)-G a=(G (f j)-r)-(G a-r) by abel]
    linarith [norm_sub_le (G (f j)-r) (G a-r)]
  have h0:=actualPackedCutoffLpReferenceEnergyStrong F hF hFb hlim a.1.1 (hfin a)
  obtain ⟨s,hs⟩:=eventually_atTop.mp (h0 (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (show 0<δ^2 by positivity))))
  refine ⟨max (max m n) s,fun i hi j hj=>?_⟩
  have hia:E (Q i a.1.1-a.1.1)≤ENNReal.ofReal (δ^2):=(hs i ((le_max_right _ _).trans hi)).le
  let d:GlobalCloudL2:=(f j).1.1-a.1.1
  have hde:E d≤ENNReal.ofReal (δ^2):=hda j ((le_max_left _ _).trans hj)
  have hdQ:E (Q i d-d)≤4*ENNReal.ofReal (δ^2):=by
    apply (actualGlobalReferenceExchangeEnergySub _ _).trans
    exact (mul_le_mul_left' (add_le_add ((hQ i d).trans hde) hde) 2).trans_eq (by ring)
  have heq:Q i (f j).1.1-(f j).1.1=(Q i d-d)+(Q i a.1.1-a.1.1):=by
    unfold d Q
    rw [actualPackedCutoffLpSub];abel
  have hD:E (Q i (f j).1.1-(f j).1.1)≤10*ENNReal.ofReal (δ^2):=by
    rw [heq,show (Q i d-d)+(Q i a.1.1-a.1.1)=(Q i d-d)-(-(Q i a.1.1-a.1.1)) by abel]
    apply (actualGlobalReferenceExchangeEnergySub _ _).trans
    have hh:E (-(Q i a.1.1-a.1.1))=E (Q i a.1.1-a.1.1):=by
      unfold E
      rw [actualGlobalReferenceExchangeEnergyRaw,actualGlobalReferenceExchangeEnergyRaw]
      apply tsum_congr;intro n
      unfold complexExchangeEnergy
      apply tsum_congr;intro e
      split_ifs
      · rw [lp.coeFn_neg]
        change ENNReal.ofReal (‖-(Q i a.1.1-a.1.1) e.2- -(Q i a.1.1-a.1.1) (swapSet e.1.1 e.1.2 e.2)‖^2)=_
        rw [show -(Q i a.1.1-a.1.1) e.2- -(Q i a.1.1-a.1.1) (swapSet e.1.1 e.1.2 e.2)= -((Q i a.1.1-a.1.1) e.2-(Q i a.1.1-a.1.1) (swapSet e.1.1 e.1.2 e.2)) by ring,norm_neg]
      · rfl
    change 2*(E (Q i d-d)+E (-(Q i a.1.1-a.1.1)))≤_
    rw [hh]
    exact (mul_le_mul_left' (add_le_add hdQ hia) 2).trans_eq (by ring)
  have hDf:E (Q i (f j).1.1-(f j).1.1)≠⊤:=ne_top_of_le_ne_top (by finiteness) hD
  have hQf:E (Q i (f j).1.1)≠⊤:=ne_top_of_le_ne_top (hfin _) (hQ _ _)
  have hS:‖actualStripCyclePair ρ hρ.le hρ1.le (Q i (f j).1.1-(f j).1.1) (f j).1.1‖≤K*√(E (Q i (f j).1.1-(f j).1.1)).toReal*√(E (f j).1.1).toReal:=
    (actualStripCyclePairSector ρ hρ.le hρ1.le _ _ hDf (hfin _)).2
  rw [actualStripCyclePairSubLeft ρ hρ.le hρ1.le _ _ _ hQf (hfin _) (hfin _)] at hS
  have hdReal:√(E (Q i (f j).1.1-(f j).1.1)).toReal≤4*δ:=by
    have hh:=ENNReal.toReal_mono (by finiteness:10*ENNReal.ofReal (δ^2)≠⊤) hD
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    nlinarith
  have hdiag:=actualStripCyclePairSelfReZero ρ hρ.le hρ1.le (f j).1.1 (hfin _)
  calc
    _=|(actualStripCyclePair ρ hρ.le hρ1.le (Q i (f j).1.1) (f j).1.1-actualStripCyclePair ρ hρ.le hρ1.le (f j).1.1 (f j).1.1).re|:=by rw [Complex.sub_re,hdiag,sub_zero]
    _≤_:=Complex.abs_re_le_norm _
    _≤K*(4*δ)*B:=hS.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdReal hK) (hBj j ((le_max_left _ _).trans ((le_max_left _ _).trans hj))) (Real.sqrt_nonneg _) (by positivity))
    _≤ε:=by
      unfold δ
      have ht:0<10*(K+1)*(B+1):=by positivity
      have hh:K*B≤(K+1)*(B+1):=by nlinarith [mul_nonneg hK hB.le]
      rw [show K*(4*(ε/(10*(K+1)*(B+1))))*B=(4*K*B*ε)/(10*(K+1)*(B+1)) by ring,div_le_iff₀ ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hε.le]

#print axioms actualPackedCutoffLpSub
#print axioms actualPalmGraphWholeReferenceEnergy
#print axioms actualPalmStripCompletedUniformCutoff
end
end ASEPTwoPin
