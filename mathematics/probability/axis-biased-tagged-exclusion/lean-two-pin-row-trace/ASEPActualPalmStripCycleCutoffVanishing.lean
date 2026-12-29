import ASEPActualPalmPackedReferenceCutoffEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPureConnectorSelfReZero (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (g:GlobalCloudL2):
    (inner ℂ g (actualPureSkewConnectorLp ρ hρ hρ1 a b g)).re=0:=by
  have H:=actualPureSkewConnectorLpAdjoint ρ hρ hρ1 a b g g
  have H':=(congrArg Complex.re H)
  have Hc:=congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) g (actualPureSkewConnectorLp ρ hρ hρ1 a b g))
  change (star (inner ℂ (actualPureSkewConnectorLp ρ hρ hρ1 a b g) g)).re=_ at Hc
  rw [Complex.star_def,Complex.conj_re] at Hc
  rw [Complex.neg_re] at H'
  linarith

theorem actualStripCyclePairSelfReZero (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g:GlobalCloudL2) (hE:actualGlobalReferenceExchangeEnergy g≠⊤):
    (actualStripCyclePair ρ hρ hρ1 g g).re=0:=by
  unfold actualStripCyclePair
  have hs:Summable (fun j:ℕ=>inner ℂ g (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ g (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ g (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)):=(actualStripCyclePairSector ρ hρ hρ1 g g hE hE).1.of_norm
  rw [Complex.sub_re,show (∑'j:ℕ,(inner ℂ g (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ g (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ g (actualStripPlaquetteCycleLp ρ hρ hρ1 j g))).re=∑'j:ℕ,(inner ℂ g (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ g (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ g (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)).re by exact Complex.reCLM.map_tsum hs]
  have ht:∀j:ℕ,(inner ℂ g (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ g (actualStripUpperCycleLp ρ hρ hρ1 j g)-
    inner ℂ g (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)).re=0:=by
    intro j
    unfold actualStripLowerCycleLp actualStripUpperCycleLp actualStripPlaquetteCycleLp actualTriangleSkewLp actualPlaquetteSkewLp
    simp only [inner_add_right,Complex.add_re,Complex.sub_re,actualPureConnectorSelfReZero,add_zero,sub_zero]
  simp_rw [ht]
  rw [tsum_zero]
  unfold actualStripEndpointCycleLp actualTriangleSkewLp
  simp only [inner_add_right,Complex.add_re,actualPureConnectorSelfReZero,add_zero,sub_zero]


theorem actualGlobalReferenceExchangeEnergySub (u g:GlobalCloudL2):
    actualGlobalReferenceExchangeEnergy (u-g)≤2*(actualGlobalReferenceExchangeEnergy u+actualGlobalReferenceExchangeEnergy g):=by
  simp_rw [actualGlobalReferenceExchangeEnergyRaw]
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro n
  rw [lp.coeFn_sub]
  exact actualExchangeEnergy_sub n u g

theorem actualStripCyclePairSubLeft (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (u v g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hv:actualGlobalReferenceExchangeEnergy v≠⊤)
    (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    actualStripCyclePair ρ hρ hρ1 (u-v) g=actualStripCyclePair ρ hρ hρ1 u g-actualStripCyclePair ρ hρ hρ1 v g:=by
  have hU:Summable (fun j:ℕ=>inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)-
    inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)):=(actualStripCyclePairSector ρ hρ hρ1 u g hu hg).1.of_norm
  have hV:Summable (fun j:ℕ=>inner ℂ v (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ v (actualStripUpperCycleLp ρ hρ hρ1 j g)-
    inner ℂ v (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)):=(actualStripCyclePairSector ρ hρ hρ1 v g hv hg).1.of_norm
  unfold actualStripCyclePair
  simp_rw [inner_sub_left]
  have he:∀j:ℕ,(inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)-inner ℂ v (actualStripLowerCycleLp ρ hρ hρ1 j g))+
    (inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ v (actualStripUpperCycleLp ρ hρ hρ1 j g))-
    (inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)-inner ℂ v (actualStripPlaquetteCycleLp ρ hρ hρ1 j g))=
    (inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g))-
    (inner ℂ v (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ v (actualStripUpperCycleLp ρ hρ hρ1 j g)-inner ℂ v (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)):=by intro j;ring
  simp_rw [he]
  rw [hU.tsum_sub hV]
  ring

theorem actualStripCyclePairReferenceStrong (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤) (u:ℕ→GlobalCloudL2)
    (hu:∀i,actualGlobalReferenceExchangeEnergy (u i)≠⊤)
    (hl:Tendsto (fun i=>actualGlobalReferenceExchangeEnergy (u i-g)) atTop (𝓝 0)):
    Tendsto (fun i=>actualStripCyclePair ρ hρ hρ1 (u i) g) atTop (𝓝 (actualStripCyclePair ρ hρ hρ1 g g)):=by
  let K:ℝ:=324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4
  have hdiff:∀i,actualGlobalReferenceExchangeEnergy (u i-g)≠⊤:=fun i=>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hu i,hE⟩))
      (actualGlobalReferenceExchangeEnergySub (u i) g)
  have H:∀i,‖actualStripCyclePair ρ hρ hρ1 (u i) g-actualStripCyclePair ρ hρ hρ1 g g‖≤
      K*Real.sqrt (actualGlobalReferenceExchangeEnergy (u i-g)).toReal*Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
    intro i
    rw [←actualStripCyclePairSubLeft ρ hρ hρ1 (u i) g g (hu i) hE hE]
    exact (actualStripCyclePairSector ρ hρ hρ1 (u i-g) g (hdiff i) hE).2
  have ht:Tendsto (fun i=> (actualGlobalReferenceExchangeEnergy (u i-g)).toReal) atTop (𝓝 0):=by
    simpa using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hl
  have hlim:Tendsto (fun i=>K*Real.sqrt (actualGlobalReferenceExchangeEnergy (u i-g)).toReal*
      Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht)).mul tendsto_const_nhds
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hlim ε hε
  refine ⟨N,fun i hi=>?_⟩
  rw [dist_eq_norm]
  exact (H i).trans_lt ((abs_lt.mp (by simpa [Real.dist_eq] using hN i hi)).2)

theorem actualStripCyclePackedCutoffReVanish (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (g:GlobalCloudL2)
    (hE:actualGlobalReferenceExchangeEnergy g≠⊤)
    (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n)) (hb:∀i n z,0≤p i n z∧p i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1)):
    Tendsto (fun i=>(actualStripCyclePair ρ hρ hρ1 (actualPackedCutoffLp (p i) (hp i) (hb i) g) g).re) atTop (𝓝 0):=by
  have h:=actualStripCyclePairReferenceStrong ρ hρ hρ1 g hE (fun i=>actualPackedCutoffLp (p i) (hp i) (hb i) g)
    (fun i=>ne_top_of_le_ne_top hE (actualPackedCutoffLpReferenceEnergy (p i) (hp i) (hb i) g))
    (actualPackedCutoffLpReferenceEnergyStrong p hp hb hlim g hE)
  have H:=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa [actualStripCyclePairSelfReZero ρ hρ hρ1 g hE] using H

#print axioms actualStripCyclePackedCutoffReVanish
#print axioms actualStripCyclePairSelfReZero
end
end ASEPTwoPin
