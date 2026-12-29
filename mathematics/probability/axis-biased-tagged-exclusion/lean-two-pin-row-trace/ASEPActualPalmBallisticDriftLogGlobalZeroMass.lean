import ASEPActualPalmBallisticDriftLogZeroMassBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualBallisticDriftLogGlobalZeroMassBound (T q α ρ c γ:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1)
    (v:Fin 2→ℝ) (u:ℕ→GlobalCloudL2) (hu:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤) (Zstar:ℝ≥0∞) (hZstar:Zstar≠⊤)
    (hZ:∀(n:ℕ)(hn:0<n)(lam:ℝ)(hlam:0<lam),
      let x:ℝ:=(n:ℝ)+1
      let t:=T*x
      let w:=x^(-q)
      let ht:1≤t:=by apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
      actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v (u n)≤Zstar):
    let L:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    let E:=∑'n,complexExchangeEnergy n (u n)
    let H:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
    (∑'k:ℕ,ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1)))≤
      L*((1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)+H*E:=by
  intro L E H
  let Lk:=fun n:ℕ=>ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
  have hL:L≠⊤:=ballisticLowCoeff_tsum _ _ _ _ _ _ (by linarith) hc hγ (by positivity) (by linarith)
  have hpt(k:ℕ):ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))≤
      Lk (k+1)*((1/4)*E)^(1/2:ℝ)*Zstar^(1/2:ℝ)+H*complexExchangeEnergy (k+1) (u (k+1)):=by
    have h:=actualBallisticDriftLogZeroMassBound (k+1) (by omega) T q α ρ c γ hT hα hα1 hc hγ1 v (u (k+1)) (hu (k+1)) Zstar hZstar (hZ (k+1) (by omega))
    change ENNReal.ofReal ((((k+1:ℕ):ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))≤_ at h
    apply h.trans
    gcongr
    exact ENNReal.le_tsum (k+1)
  have h0: (∑'k:ℕ,Lk (k+1))≤L:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective Lk
  have h1: (∑'k:ℕ,complexExchangeEnergy (k+1) (u (k+1)))≤E:=ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  apply (ENNReal.tsum_le_tsum hpt).trans
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  gcongr

#print axioms actualBallisticDriftLogGlobalZeroMassBound
end
end ASEPTwoPin
