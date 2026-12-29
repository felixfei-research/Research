import ASEPActualPalmBallisticCompletedCutoffLogCauchy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1800000

theorem actualCommonLowRadiusZeroMassBound (n:ℕ) (hn:0<n) (t w α r ρ:ℝ)
    (ht:1≤t) (hw:0<w) (hα:0<α) (hα1:α<1) (hr:0≤r)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0) (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀μ:ℝ,∀hμ:0<μ,actualDegreeBallisticZ n hn μ t w α ρ 8 hμ ht v u≤Zstar):
    actualCommonLowRadiusMass n hn r ρ v u (actualReferenceVecL2 u)≤
      ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-α))*r^((1-α)/2)*lowDriftLogConstant (1-α) (n+1))) *
      ((1/4)*complexExchangeEnergy n u)^(1/2:ℝ)*Zstar^(1/2:ℝ):=by
  let L:=ENNReal.ofReal (Real.sqrt t/w*(((|ρ| * ∑j:Fin 2,|v j|)^(1-α))*r^((1-α)/2)*lowDriftLogConstant (1-α) (n+1)))
  let E:=complexExchangeEnergy n u
  have hE:E≠⊤:=actualPalmReferenceEnergyFinite n u
  let lam:=fun i:ℕ=>((i:ℝ)+1)⁻¹
  have hlam:∀i,0<lam i:=fun i=>by unfold lam;positivity
  have Hbound (i:ℕ):actualCommonLowRadiusMass n hn r ρ v u (actualReferenceVecL2 u)≤
      L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ):=by
    have hh:=actualCommonLowRadiusBallistic n hn (lam i) t w α r ρ (hlam i) ht hw hα hα1 hr v u
    change _≤L*(actualDegreeBallisticA n hn (lam i) r u)^(1/2:ℝ)*(actualDegreeBallisticZ n hn (lam i) t w α ρ r (hlam i) ht v u)^(1/2:ℝ) at hh
    apply hh.trans
    have hA:=actualBallisticDegreeAFullBound n hn (lam i) r (hlam i).le u hu
    have hZb:actualDegreeBallisticZ n hn (lam i) t w α ρ r (hlam i) ht v u≤Zstar:=by
      exact ((actualBallisticDegreeZLeFull n hn (lam i) t w α ρ _ (hlam i) ht hα.le v u).trans_eq
        (actualBallisticDegreeZFullExact n hn (lam i) t w α ρ (hlam i) ht hα.le v u).symm).trans (hZ (lam i) (hlam i))
    gcongr
  have hL:Tendsto lam atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hA:Tendsto (fun i=>ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E) atTop (𝓝 ((1/4)*E)):=by
    simpa only [zero_mul,ENNReal.ofReal_zero,zero_add] using (ENNReal.tendsto_ofReal (hL.mul (tendsto_const_nhds (x:=‖u‖^2)))).add (tendsto_const_nhds (x:=(1/4)*E))
  have hpow:Tendsto (fun i=>(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)) atTop (𝓝 (((1/4)*E)^(1/2:ℝ))):=
    ((ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto).comp hA
  have h1:Tendsto (fun i=>L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)) atTop (𝓝 (L*((1/4)*E)^(1/2:ℝ))):=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by finiteness)) hpow (Or.inr (by unfold L;finiteness))
  have h2:Tendsto (fun i=>L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)) atTop (𝓝 (L*((1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ))):=
    ENNReal.Tendsto.mul h1 (Or.inr (by finiteness)) tendsto_const_nhds (Or.inr (by unfold L;finiteness))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h2 (Eventually.of_forall Hbound)

#print axioms actualCommonLowRadiusZeroMassBound
end
end ASEPTwoPin
