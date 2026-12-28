import ASEPActualEnergyCompletionNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCompletedLowRP (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hg:∀ k,Summable fun B=>‖g k B‖^2)
    (hfcard:∀ k B,B.card≠n→f k B=0) (hgcard:∀ k B,B.card≠n→g k B=0)
    (hEf:∀ k,complexExchangeEnergy n (f k)≠⊤) (hEg:∀ k,complexExchangeEnergy n (g k)≠⊤)
    (hcf:actualEnergyCauchy n f) (hcg:actualEnergyCauchy n g):
    ∃ (E F:ℝ≥0∞) (a b:ℂ),E≠⊤ ∧ F≠⊤ ∧
      Tendsto (fun k=>complexExchangeEnergy n (f k)) atTop (𝓝 E) ∧
      Tendsto (fun k=>complexExchangeEnergy n (g k)) atTop (𝓝 F) ∧
      Tendsto (fun k=>actualRPFormL2 (actualPhysicalBallProjection n hn δ (f k) (hf k)) (g k)) atTop (𝓝 a) ∧
      Tendsto (fun k=>actualRPFormL2 (f k) (actualPhysicalBallProjection n hn δ (g k) (hg k))) atTop (𝓝 b) ∧
      ENNReal.ofReal ((‖a‖+‖b‖)^2)≤
      4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3*F*E:=by
  let p:=fun k=>actualPhysicalBallProjection n hn δ (f k) (hf k)
  let q:=fun k=>actualPhysicalBallProjection n hn δ (g k) (hg k)
  have hp:∀ k,Summable fun B=>‖p k B‖^2:=fun k=>actualPhysicalBallL2 n hn δ (f k) (hf k)
  have hq:∀ k,Summable fun B=>‖q k B‖^2:=fun k=>actualPhysicalBallL2 n hn δ (g k) (hg k)
  have hpc:∀ k B,B.card≠n→p k B=0:=fun k=>actualPhysicalBallProjection_homogeneous n hn δ (f k) (hf k)
  have hqc:∀ k B,B.card≠n→q k B=0:=fun k=>actualPhysicalBallProjection_homogeneous n hn δ (g k) (hg k)
  have hpE:∀ k,complexExchangeEnergy n (p k)≠⊤:=fun k=>ne_top_of_le_ne_top (hEf k) (actualPhysicalBallEnergyContraction n hn δ (f k) (hf k))
  have hqE:∀ k,complexExchangeEnergy n (q k)≠⊤:=fun k=>ne_top_of_le_ne_top (hEg k) (actualPhysicalBallEnergyContraction n hn δ (g k) (hg k))
  obtain ⟨E,hE,hElim⟩:=actualEnergyLimit_exists n f hEf hcf
  obtain ⟨F,hF,hFlim⟩:=actualEnergyLimit_exists n g hEg hcg
  obtain ⟨a,ha⟩:=actualRPCompletion_exists n hn p g hp hg hpc hgcard hpE hEg (actualBall_energyCauchy n hn δ f hf hcf) hcg
  obtain ⟨b,hb⟩:=actualRPCompletion_exists n hn f q hf hq hfcard hqc hEf hqE hcf (actualBall_energyCauchy n hn δ g hg hcg)
  refine ⟨E,F,a,b,hE,hF,hElim,hFlim,ha,hb,?_⟩
  let C:ℝ≥0∞:=4*(24+9*(4608:ℝ≥0∞)^2)*ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^3
  have hC:C≠⊤:=by
    unfold C
    finiteness
  have h₁:Tendsto (fun k=>ENNReal.ofReal ((‖actualRPFormL2 (p k) (g k)‖+‖actualRPFormL2 (f k) (q k)‖)^2)) atTop
      (𝓝 (ENNReal.ofReal ((‖a‖+‖b‖)^2))):=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ha.norm.add hb.norm).pow 2)
  have h₂:Tendsto (fun k=>C*complexExchangeEnergy n (g k)*complexExchangeEnergy n (f k)) atTop (𝓝 (C*F*E)):=by
    have hh:Tendsto (fun k=>C*complexExchangeEnergy n (g k)) atTop (𝓝 (C*F)):=
      ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hF) hFlim (Or.inr hC)
    exact ENNReal.Tendsto.mul hh (Or.inr hE) hElim (Or.inr (ENNReal.mul_ne_top hC hF))
  exact le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall (fun k=>actualLowRPBallSymmetric n hn δ hd0 hd (f k) (g k) (hf k) (hg k) (hfcard k) (hgcard k)))

#print axioms actualCompletedLowRP
end
end ASEPTwoPin
