import ASEPActualPalmScaledTightComparison
import ASEPActualPalmTaggedResidualScaledModulus
import ASEPActualPalmTaggedProxyMartingaleScaledModulus
import ASEPActualPalmTaggedProxyDisplacementPathApprox
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmTaggedProxyHorizon (n:ℕ):NNReal:=(((n+1)^10:ℕ):NNReal)

theorem actualPalmTaggedProxyHorizonPositive (n:ℕ):0<actualPalmTaggedProxyHorizon n:=by unfold actualPalmTaggedProxyHorizon;positivity

theorem actualPalmTaggedProxyHorizonSqrt (n:ℕ):Real.sqrt (actualPalmTaggedProxyHorizon n:ℝ)=actualPalmCorrectorGridScale n:=by
  unfold actualPalmTaggedProxyHorizon actualPalmCorrectorGridScale
  push_cast
  rw [show (10:ℕ)=5*2 by norm_num,pow_mul,Real.sqrt_sq (by positivity)]

theorem actualPalmTaggedProxyHorizonTendsto:Tendsto (fun n=>(actualPalmTaggedProxyHorizon n:ℝ)) atTop atTop:=by
  apply tendsto_atTop_mono (fun n:ℕ=>show (n:ℝ)≤(actualPalmTaggedProxyHorizon n:ℝ) from by
    unfold actualPalmTaggedProxyHorizon
    push_cast
    have h:1≤(n:ℝ)+1:=by linarith [show 0≤(n:ℝ) by positivity]
    exact (le_add_of_nonneg_right (by norm_num)).trans (le_self_pow₀ h (by decide))) tendsto_natCast_atTop_atTop

theorem actualPalmTaggedPhysicalDriftScaledTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    actualPalmScaledModulusTight (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      (fun _ t a=>actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a)
      actualPalmTaggedProxyHorizon:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let T:=actualPalmTaggedProxyHorizon
  let M:=fun n=>actualPalmCloudGraphM ρ hρ hρ1 p hp hpos (actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k n)
    (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n)
  let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
  let F:=actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp b)
  let X:=fun _ :ℕ=>fun t a=>actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a
  let Y:=fun n t a=>M n t a+F t a
  have hM:actualPalmScaledModulusTight μ M T:=by
    apply actualPalmScaledModulusTightFromBound μ M T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    obtain ⟨C,hC,H⟩:=actualPalmTaggedProxyMartingaleScaledModulus ρ hρ hρ1 p hp hpos k hv δ hδ
    exact ⟨C,hC,by filter_upwards [H] with n hn;exact fun m hm ε hε=>hn (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε⟩
  have hF:actualPalmScaledModulusTight μ (fun _=>F) T:=by
    apply actualPalmScaledModulusTightFromBound μ (fun _=>F) T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    let d:=Real.sqrt (δ/128)
    have hd:0<d:=Real.sqrt_pos.mpr (by positivity)
    obtain ⟨C,hC,H⟩:=actualPalmTaggedResidualScaledModulus ρ hρ hρ1 p hp hpos hx hy k hv d hd
    refine ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>?_⟩
    have h:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
    rw [show d^2=δ/128 from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by norm_num: (128:ℝ)≠0)] at h
    exact h
  apply actualPalmScaledModulusTightTransfer μ X Y T (actualPalmScaledModulusTightAdd μ M (fun _=>F) T hM hF)
  intro ε hε
  unfold actualPalmScaledPathDifferenceEvent X Y T
  simp_rw [actualPalmTaggedProxyHorizonSqrt]
  exact actualPalmTaggedProxyDisplacementPathApprox ρ hρ hρ1 p hp hpos hx hy k hv ε hε

#print axioms actualPalmTaggedProxyHorizon
#print axioms actualPalmTaggedProxyHorizonPositive
#print axioms actualPalmTaggedProxyHorizonSqrt
#print axioms actualPalmTaggedProxyHorizonTendsto
#print axioms actualPalmTaggedPhysicalDriftScaledTight
end
end ASEPTwoPin
