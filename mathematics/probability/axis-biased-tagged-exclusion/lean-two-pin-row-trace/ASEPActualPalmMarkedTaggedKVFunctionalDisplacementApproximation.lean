import ASEPActualPalmMarkedPhysicalSubTimeTail
import ASEPActualPalmMarkedCompletedEnvScaledModulus
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedTaggedKVFunctionalDisplacementApproximation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (u:ActualPalmArrowL2),
      let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      (∀t,∃hG:MemLp (M t) 2 μ,
        ‖actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k t+hG.toLp (M t)‖^2=
          (t:ℝ)*‖actualPalmRawTagArrowField ρ p k+u‖^2)∧
      actualPalmMarkedNaturalMartingaleProperty μ M∧
      (∀ε:ℝ,0<ε→Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤actualPalmTaggedProxyHorizon n∧
        ε*actualPalmCorrectorGridScale n < |actualPalmMarkedCenteredAxisDisplacement ρ p k t a-
          actualPalmMarkedAxisRawMartingale p k t a-M t a|}) atTop (𝓝 0)):=by
  obtain ⟨V,g,hg,u,r,hr,hR,hMass,hDef,hU,hMeas,hAd,hL,hM,hA⟩:=actualPalmMarkedTaggedKVActualMartingalePath ρ hρ hρ1 p hp hpos hx hy k hv
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hL':∀t,∃hG:MemLp (M t) 2 μ,
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t))):=by
      intro t;obtain ⟨hG,hLim,_,_⟩:=hL t;exact ⟨hG,hLim⟩
  have hMar:actualPalmMarkedNaturalMartingaleProperty μ M:=⟨hAd,fun t=>(hL t).choose.integrable (by norm_num),hM⟩
  have hRc:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)):=by
    filter_upwards [hA] with a ha;exact ha.2.1
  refine ⟨V,g,r,u,fun t=>?_,hMar,?_⟩
  · obtain ⟨hG,_,_,hE⟩:=hL t
    exact ⟨hG,hE⟩
  let X:=fun _ :ℕ=>fun t a=>actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a
  let Y:=fun _ :ℕ=>M
  let T:=actualPalmTaggedProxyHorizon
  have hX:actualPalmScaledModulusTight μ X T:=actualPalmTaggedPhysicalDriftScaledTight ρ hρ hρ1 p hp hpos hx hy k hv
  have hY:actualPalmScaledModulusTight μ Y T:=by
    apply actualPalmScaledModulusTightFromBound μ Y T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    let d:=Real.sqrt δ
    have hd:0<d:=Real.sqrt_pos.mpr hδ
    obtain ⟨C,hC,H⟩:=actualPalmMarkedCompletedEnvScaledModulus ρ hρ hρ1 p hp hpos V g hg hR u hU M hMar hL' hRc d hd
    exact ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>by
      have h:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
      rw [show d^2=δ from Real.sq_sqrt hδ.le] at h
      exact h⟩
  have hFixed:∀m:ℕ,∀j:Fin m,∀ε:ℝ,0<ε→
      Tendsto (fun n=>μ {a|ε*Real.sqrt (T n:ℝ)<
        |X n ((j.val:NNReal)*(T n/(m:NNReal))) a-Y n ((j.val:NNReal)*(T n/(m:NNReal))) a|}) atTop (𝓝 0):=by
    intro m j ε hε
    let τ:=fun n=>(j.val:NNReal)*(actualPalmMarkedKVTime n/(m:NNReal))
    have hτ:∀n,τ n≤actualPalmMarkedKVTime n:=by
      intro n
      simpa [τ] using actualPalmScaledGridPointLE (actualPalmMarkedKVTime n) m j 0 (zero_le _)
    let Z:=fun n a=>actualPalmMarkedCenteredAxisDisplacement ρ p k (τ n) a-
      actualPalmMarkedAxisRawMartingale p k (τ n) a-M (τ n) a
    have hZ:∀n,MemLp (Z n) 2 μ:=by
      intro n
      let G:=actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)
      have hE:Z n=ᵐ[μ] fun a=>actualPalmMarkedSupIntegrated G 0 (τ n) a-M (τ n) a:=by
        filter_upwards [actualPalmMarkedCenteredAxisDisplacementRawDriftAE ρ hρ hρ1 p hp hpos k] with a ha
        unfold Z G
        rw [ha (τ n)]
        ring
      exact (memLp_congr_ae hE).mpr ((actualPalmMarkedSupIntegratedL2 μ G 0 (τ n)).sub (hL' (τ n)).choose)
    have H:=actualPalmMarkedPhysicalSubTimeApproximation ρ hρ hρ1 p hp hpos k V g hg u M hR hMass hDef hU hL' τ hτ
    have Htail:=actualPalmDiffusiveSubTimeTail μ Z hZ H ε hε
    let N:=fun n:ℕ=>(n+1)^10-1
    have HN:=actualPalmTaggedProxyHorizonSubsequence
    dsimp only at HN
    have Hcomp:=Htail.comp HN.1
    change Tendsto (fun n=>μ {a|ε*Real.sqrt (actualPalmMarkedKVTime (N n):ℝ)< |Z (N n) a|}) atTop (𝓝 0) at Hcomp
    unfold Z τ at Hcomp
    have hN (n:ℕ):actualPalmMarkedKVTime (N n)=T n:=HN.2 n
    simp_rw [hN] at Hcomp
    exact Hcomp
  have H:=actualPalmScaledTightComparison μ X Y T actualPalmTaggedProxyHorizonPositive hX hY hFixed
  intro ε hε
  have Hε:=H ε hε
  unfold actualPalmScaledPathDifferenceEvent X Y T at Hε
  simp_rw [actualPalmTaggedProxyHorizonSqrt] at Hε
  exact Hε

#print axioms actualPalmMarkedTaggedKVFunctionalDisplacementApproximation
end
end ASEPTwoPin
