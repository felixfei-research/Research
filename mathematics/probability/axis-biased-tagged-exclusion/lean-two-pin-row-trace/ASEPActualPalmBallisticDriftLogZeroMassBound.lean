import ASEPActualPalmBallisticZSubBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualBallisticDriftLogZeroMassBound (n:ℕ) (hn:0<n) (T q α ρ c γ:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:γ≤1)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0) (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀lam:ℝ,∀hlam:0<lam,
      let x:ℝ:=(n:ℝ)+1
      let t:=T*x
      let w:=x^(-q)
      let ht:1≤t:=by apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
      actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u≤Zstar):
    let x:ℝ:=(n:ℝ)+1
    ENNReal.ofReal (x⁻¹^3)*actualDegreeDriftLogMass n ρ v u≤
      ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)*
      ((1/4)*complexExchangeEnergy n u)^(1/2:ℝ)*Zstar^(1/2:ℝ)+
      ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)*complexExchangeEnergy n u:=by
  intro x
  let t:=T*x
  let w:=x^(-q)
  have ht:1≤t:=by apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
  let L:=ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  let H:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  let E:=complexExchangeEnergy n u
  have hE:E≠⊤:=actualPalmReferenceEnergyFinite n u
  let lam:=fun i:ℕ=>((i:ℝ)+1)⁻¹
  have hlam:∀i,0<lam i:=fun i=>by unfold lam;positivity
  have Hbound (i:ℕ):ENNReal.ofReal (x⁻¹^3)*actualDegreeDriftLogMass n ρ v u≤
      L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)+H*E:=by
    have hh:=actualDegreeBallisticWeighted n hn (lam i) T q α ρ c γ (hlam i) hT hα hα1 hc hγ v u
    change ENNReal.ofReal (x⁻¹^3)*actualDegreeDriftLogMass n ρ v u≤L*(actualDegreeBallisticA n hn (lam i) (ballisticDegreeRadius c γ n) u)^(1/2:ℝ)*(actualDegreeBallisticZ n hn (lam i) t w α ρ (ballisticDegreeRadius c γ n) (hlam i) ht v u)^(1/2:ℝ)+H*E at hh
    apply hh.trans
    have hA:=actualBallisticDegreeAFullBound n hn (lam i) (ballisticDegreeRadius c γ n) (hlam i).le u hu
    have hZb:actualDegreeBallisticZ n hn (lam i) t w α ρ (ballisticDegreeRadius c γ n) (hlam i) ht v u≤Zstar:=by
      exact ((actualBallisticDegreeZLeFull n hn (lam i) t w α ρ _ (hlam i) ht hα.le v u).trans_eq
        (actualBallisticDegreeZFullExact n hn (lam i) t w α ρ (hlam i) ht hα.le v u).symm).trans (hZ (lam i) (hlam i))
    gcongr <;> norm_num
  have hL:Tendsto lam atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hA:Tendsto (fun i=>ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E) atTop (𝓝 ((1/4)*E)):=by
    simpa only [zero_mul,ENNReal.ofReal_zero,zero_add] using (ENNReal.tendsto_ofReal (hL.mul (tendsto_const_nhds (x:=‖u‖^2)))).add (tendsto_const_nhds (x:=(1/4)*E))
  have hpow:Tendsto (fun i=>(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)) atTop (𝓝 (((1/4)*E)^(1/2:ℝ))):=by
    exact ((ENNReal.continuous_rpow_const (y:=(1/2:ℝ))).continuousAt.tendsto).comp hA
  have h1:Tendsto (fun i=>L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)) atTop (𝓝 (L*((1/4)*E)^(1/2:ℝ))):=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by finiteness)) hpow (Or.inr (by unfold L;finiteness))
  have h2:Tendsto (fun i=>L*(ENNReal.ofReal (lam i*‖u‖^2)+(1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)) atTop (𝓝 (L*((1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ))):=
    ENNReal.Tendsto.mul h1 (Or.inr (by finiteness)) tendsto_const_nhds (Or.inr (by unfold L;finiteness))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (h2.add tendsto_const_nhds) (Eventually.of_forall Hbound)

#print axioms actualBallisticDriftLogZeroMassBound
end
end ASEPTwoPin
