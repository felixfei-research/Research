import ASEPActualBulkPhysicalCutoffIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBulkPhysicalCutoffBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (M1 M2 γ c C R:ℝ) (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (n:ℕ) (hn:0<n) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hfE:complexExchangeEnergy n f≠⊤) (hgE:complexExchangeEnergy (n+1) g≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v):
    let F:=actualPhysicalBoundedMultiplier n hn (actualCutoffTorusSymbol χ1 χ2 γ c C R n)
      (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n) (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n) f hf
    let G:=actualPhysicalBoundedMultiplier (n+1) (by omega) (actualCutoffTorusSymbol χ1 χ2 γ c C R (n+1))
      (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R (n+1)) (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R (n+1)) g hg
    ENNReal.ofReal (‖actualBulkPhysicalPairing n v f G-actualBulkPhysicalPairing n v F g‖)≤
      ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*((M1/2+M2)/R)/2)*
        (complexExchangeEnergy n f+complexExchangeEnergy (n+1) g):=by
  intro F G
  have hEq:=actualBulkPhysicalCutoffIdentity n hn v hv hvN
    (actualCutoffTorusSymbol χ1 χ2 γ c C R n) (actualCutoffTorusSymbol χ1 χ2 γ c C R (n+1))
    (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R (n+1))
    (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R n) (actualCutoffTorusSymbol_bound χ1 χ2 hχ1 hχ2 γ c C R (n+1))
    f g hf hg hfE
  change actualBulkPhysicalPairing n v f G-actualBulkPhysicalPairing n v F g=_ at hEq
  rw [hEq,ofReal_norm]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp_rw [←ofReal_norm]
  simpa only [Complex.ofReal_sub] using actualBulkIntegratedCutoff χ1 χ2 M1 M2 γ c C R hR hM1 hM2 hγ hγ1 hc hC hχ1 hχ2 hLip1 hLip2 n hn f g hf hg hfE hgE v hv hvN

#print axioms actualBulkPhysicalCutoffBound
end
end ASEPTwoPin
