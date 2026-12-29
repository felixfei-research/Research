import ASEPActualPalmEnergyDualPairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2500000

def actualFixedCutoffLpLinear (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1):
    GlobalCloudL2→ₗ[ℂ] GlobalCloudL2 where
  toFun:=actualFixedCutoffLp n hn p hp hb
  map_add' f g:=by
    have h:=actualFixedCutoffLpSub n hn p hp hb (f+g) g
    rw [add_sub_cancel_right] at h
    exact sub_eq_iff_eq_add.mp h.symm
  map_smul' c f:=by
    apply lp.ext;funext B
    rw [lp.coeFn_smul]
    change actualPhysicalBoundedMultiplier n hn p hp hb (c • f:GlobalCloudL2) _ B=c*actualPhysicalBoundedMultiplier n hn p hp hb f _ B
    simpa only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] using congrFun (actualPhysicalBoundedMultiplier_scale n hn p hp hb c f (actualReferenceVecL2 f)) B

theorem actualFixedCutoffGappedEnergyMass (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (δ:ℝ) (hδ:0<δ) (hgap:∀z:UnitTorus2,physicalMomentumRadius z<δ→p z=0) (u:GlobalCloudL2):
    ENNReal.ofReal (δ^2)*ENNReal.ofReal (‖actualFixedCutoffLp n hn p hp hb u‖^2)≤
      8*(n:ℝ≥0∞)*complexExchangeEnergy n u:=by
  let f:=actualFixedCutoffLp n hn p hp hb u
  have hband:∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)=0:=by
    filter_upwards [actualReferenceFiberBoundedMultiplier n hn p hp hb u] with z hz h
    unfold actualFiberMass
    have hzero(B:Finset Site):actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z B=0:=by
      change actualReferenceFiberOfSpectrum n hn (actualFixedCutoffLp n hn p hp hb u) _ z B=0
      rw [hz B,hgap z h,Complex.ofReal_zero,zero_mul]
    simp_rw [hzero,norm_zero,zero_pow (by norm_num: (2:ℕ)≠0),ENNReal.ofReal_zero,tsum_zero]
  have he:=actualHighBandMass n hn f (actualReferenceVecL2 f) δ hδ hband
  rw [actualPalmHomogeneousMassExact n f (actualFixedCutoffLpHomogeneous n hn p hp hb u)] at he
  exact he.trans (mul_le_mul_left' (actualFixedCutoffLpEnergy n hn p hp hb u) _)

theorem actualPalmEnergyGappedExtractionBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (n:ℕ) (hn:0<n) (q:UnitTorus2→ℝ) (hq:Measurable q) (hb:∀z,0≤q z∧q z≤1)
    (δ:ℝ) (hδ:0<δ) (hgap:∀z:UnitTorus2,physicalMomentumRadius z<δ→q z=0)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let M:=500/min ((p 0+p 1)/8) ((p 2+p 3)/8)
    ‖actualFixedCutoffLp n hn q hq hb a.1‖≤(Real.sqrt (4*(n:ℝ)*M)/δ)*‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha‖:=by
  intro M
  let E:=∑'k:ℕ,complexExchangeEnergy k (actualCloudDegreeLpRestriction a.1 k)
  let G:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha
  have hM:0≤M:=by unfold M;positivity
  have hE:=actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha
  have hEfin:E≠⊤:=hE.1
  have hr:0<min ((p 0+p 1)/8) ((p 2+p 3)/8):=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  have hEb:E.toReal≤M*actualPalmGraphEnergy a:=by
    unfold M
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    have hh:=hE.2
    change min ((p 0+p 1)/8) ((p 2+p 3)/8)*E.toReal≤500*actualPalmGraphEnergy a at hh
    linarith
  have hEn:complexExchangeEnergy n a.1≤E:=by
    unfold E
    rw [←actualCloudDegreeRestrictionEnergy a.1 n]
    exact ENNReal.le_tsum n
  have hA:ENNReal.ofReal (δ^2)*ENNReal.ofReal (‖actualFixedCutoffLp n hn q hq hb a.1‖^2)≤8*(n:ℝ≥0∞)*E:=
    (actualFixedCutoffGappedEnergyMass n hn q hq hb δ hδ hgap a.1).trans (mul_le_mul_left' hEn _)
  have hAr:=ENNReal.toReal_mono (by finiteness) hA
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_natCast,ENNReal.toReal_ofNat] at hAr
  have hG:‖G‖^2=2*actualPalmGraphEnergy a:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos a ha
  have hC:0≤4*(n:ℝ)*M:=by positivity
  have hSq:(Real.sqrt (4*(n:ℝ)*M)/δ*‖G‖)^2=(4*(n:ℝ)*M)/(δ^2)*‖G‖^2:=by
    rw [mul_pow,div_pow,Real.sq_sqrt hC]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change _≤(Real.sqrt (4*(n:ℝ)*M)/δ*‖G‖)^2
  rw [hSq,div_mul_eq_mul_div,le_div_iff₀ (by positivity:0<δ^2)]
  have hhh:=mul_le_mul_of_nonneg_left hEb (by positivity:0≤8*(n:ℝ))
  nlinarith [congrArg (fun x:ℝ=>4*(n:ℝ)*M*x) hG]

theorem actualPalmEnergyGappedExtractionExtension (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (n:ℕ) (hn:0<n) (q:UnitTorus2→ℝ) (hq:Measurable q) (hb:∀z,0≤q z∧q z≤1)
    (δ:ℝ) (hδ:0<δ) (hgap:∀z:UnitTorus2,physicalMomentumRadius z<δ→q z=0):
    ∃ S:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] GlobalCloudL2,
      ∀a:GlobalCloudL2×GlobalCloudL2,∀ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        S ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩=
        actualFixedCutoffLp n hn q hq hb a.1:=by
  let K:=(actualPalmCylinderGraph ρ p).topologicalClosure
  let G:=actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos
  let T:K→ₗ[ℂ] GlobalCloudL2:=(actualFixedCutoffLpLinear n hn q hq hb).comp ((LinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).comp K.subtype)
  let M:=500/min ((p 0+p 1)/8) ((p 2+p 3)/8)
  let B:=Real.sqrt (4*(n:ℝ)*M)/δ
  have hB:0≤B:=by unfold B;positivity
  have hT:∀a:K,‖T a‖≤B*‖G a‖:=fun a=>actualPalmEnergyGappedExtractionBound ρ hρ hρ1 p hp hpos hx hy n hn q hq hb δ hδ hgap a.1 a.2
  obtain ⟨S,hS⟩:=actualLinearMapRangeBoundedFactor G T B hB hT
  exact ⟨S,fun a ha=>hS ⟨a,ha⟩⟩

#print axioms actualFixedCutoffLpLinear
#print axioms actualFixedCutoffGappedEnergyMass
#print axioms actualPalmEnergyGappedExtractionBound
#print axioms actualPalmEnergyGappedExtractionExtension
end
end ASEPTwoPin
