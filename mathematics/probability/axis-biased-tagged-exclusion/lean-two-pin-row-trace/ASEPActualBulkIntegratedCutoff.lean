import ASEPActualBulkReferenceCutoffBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualBulkIntegratedCutoff (χ1 χ2:ℝ→ℝ) (M1 M2 γ c C R:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfE:complexExchangeEnergy n f≠⊤) (hgE:complexExchangeEnergy (n+1) g≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    let d:=fun z=>actualCutoffTorusSymbol χ1 χ2 γ c C R (n+1) z-actualCutoffTorusSymbol χ1 χ2 γ c C R n z
    let F:=fun z=>actualReferenceFiberOfSpectrum n hn f hf z
    let G:=fun z=>actualReferenceFiberOfSpectrum (n+1) (by omega) g hg z
    (∫⁻z:UnitTorus2,ENNReal.ofReal (‖(d z:ℂ)*actualBulkFiberPair n v (F z) (G z)‖))≤
      ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R)/2)*
        (complexExchangeEnergy n f+complexExchangeEnergy (n+1) g):=by
  intro d F G
  let E1:=fun z=>actualFiberEnergy n (F z)
  let E2:=fun z=>actualFiberEnergy (n+1) (G z)
  let K:=8800*(Real.log 3+1/γ+c+|Real.log C|+1)
  let W:=(M1/2+M2)/R
  have hK:0≤K:=by unfold K;positivity
  have hW:0≤W:=by unfold W;positivity
  have hh:∀ᵐ z:UnitTorus2 ∂volume,ENNReal.ofReal (‖(d z:ℂ)*actualBulkFiberPair n v (F z) (G z)‖)≤
      ENNReal.ofReal (Real.sqrt K*W/2)*(E1 z+E2 z):=by
    filter_upwards [actualBulkReferenceCutoffBound χ1 χ2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 n hn f g hf hg hfE hgE v hv hvN,
      actualReferenceFiber_ae_finite n hn f hf hfE,actualReferenceFiber_ae_finite (n+1) (by omega) g hg hgE] with z hz h1 h2
    let a:=‖(d z:ℂ)*actualBulkFiberPair n v (F z) (G z)‖
    have hs:ENNReal.ofReal (a^2)≤ENNReal.ofReal (K*W^2)*E2 z*E1 z:=hz
    have ht:ENNReal.ofReal (K*W^2)*E2 z*E1 z≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2.1) h1.1
    have h:= (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ht).2 hs
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
    let b:=Real.sqrt K*W*((E1 z).toReal+(E2 z).toReal)/2
    have hB:b^2=(K*W^2)*(((E1 z).toReal+(E2 z).toReal)/2)^2:=by
      unfold b
      rw [show Real.sqrt K*W*((E1 z).toReal+(E2 z).toReal)/2=Real.sqrt K*W*(((E1 z).toReal+(E2 z).toReal)/2) by ring,mul_pow,mul_pow,Real.sq_sqrt hK]
    have ham:(E2 z).toReal*(E1 z).toReal≤(((E1 z).toReal+(E2 z).toReal)/2)^2:=by nlinarith [sq_nonneg ((E1 z).toReal-(E2 z).toReal)]
    have hb0:0≤b:=by unfold b;positivity
    have ha:a≤b:=(sq_le_sq₀ (norm_nonneg _) hb0).1 (h.trans (by rw [hB];nlinarith [mul_le_mul_of_nonneg_left ham (show 0≤K*W^2 by positivity)]))
    change ENNReal.ofReal a≤_
    apply (ENNReal.ofReal_le_ofReal ha).trans_eq
    unfold b
    rw [show Real.sqrt K*W*((E1 z).toReal+(E2 z).toReal)/2=Real.sqrt K*W/2*((E1 z).toReal+(E2 z).toReal) by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h1.1,ENNReal.ofReal_toReal h2.1]
  apply (lintegral_mono_ae hh).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left' (actualReferenceFiberEnergy_measurable n hn f hf)]
  rw [actualReferenceEnergyDirectIntegral,actualReferenceEnergyDirectIntegral]

#print axioms actualBulkIntegratedCutoff
end
end ASEPTwoPin
