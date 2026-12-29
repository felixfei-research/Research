import ASEPActualPalmMarkedPhysicalSubTimeTail
import ASEPFiniteRangeMarkedCompletedEnvScaledModulus
import ASEPFiniteRangeActualMatchedDriftScaledTight
import ASEPFiniteRangeMarkedPhysicalSubTimeApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (hXT:actualPalmScaledModulusTight (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      (fun _ t a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a)
      actualPalmTaggedProxyHorizon)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:(ASEPFiniteRangeArrowL2 D)) (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hL':∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp (M t))))
    (hMar:asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) M)
    (hRc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a))):
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      ∀ε:ℝ,0<ε→Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤actualPalmTaggedProxyHorizon n∧
        ε*actualPalmCorrectorGridScale n < |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-
          asepFiniteRangeMarkedAxisRawMartingale D p k t a-M t a| }) atTop (𝓝 0):=by
  intro μ
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let X:=fun _ :ℕ=>fun t a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a
  let Y:=fun _ :ℕ=>M
  let T:=actualPalmTaggedProxyHorizon
  have hX:actualPalmScaledModulusTight μ X T:=hXT
  have hY:actualPalmScaledModulusTight μ Y T:=by
    apply actualPalmScaledModulusTightFromBound μ Y T actualPalmTaggedProxyHorizonTendsto
    intro δ hδ
    let d:=Real.sqrt δ
    have hd:0<d:=Real.sqrt_pos.mpr hδ
    obtain ⟨C,hC,H⟩:=asepFiniteRangeMarkedCompletedEnvScaledModulus D hD ρ hρ hρ1 p hp hpos V g hg hR u hU M hMar hL' hRc d hd
    exact ⟨C,hC,Eventually.of_forall fun n m hm ε hε=>by
      have h:=H (T n) (actualPalmTaggedProxyHorizonPositive n) m hm ε hε
      rw [show d^2=δ from Real.sq_sqrt hδ.le] at h
      exact h⟩
  have hFixed:∀m:ℕ,∀j:Fin m,∀ε:ℝ,0<ε→
      Tendsto (fun n=>μ {a|ε*Real.sqrt (T n:ℝ)<
        |X n ((j.val:NNReal)*(T n/(m:NNReal))) a-Y n ((j.val:NNReal)*(T n/(m:NNReal))) a| }) atTop (𝓝 0):=by
    intro m j ε hε
    let τ:=fun n=>(j.val:NNReal)*(actualPalmMarkedKVTime n/(m:NNReal))
    have hτ:∀n,τ n≤actualPalmMarkedKVTime n:=by
      intro n
      simpa [τ] using actualPalmScaledGridPointLE (actualPalmMarkedKVTime n) m j 0 (zero_le _)
    let Z:=fun n a=>asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k (τ n) a-
      asepFiniteRangeMarkedAxisRawMartingale D p k (τ n) a-M (τ n) a
    have hZ:∀n,MemLp (Z n) 2 μ:=by
      intro n
      let G:=asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)
      have hE:Z n=ᵐ[μ] fun a=>asepFiniteRangeMarkedSupIntegrated D G 0 (τ n) a-M (τ n) a:=by
        filter_upwards [asepFiniteRangeMarkedCenteredAxisDisplacementRawDriftAE D ρ hρ hρ1 p hp hpos k] with a ha
        unfold Z G
        rw [ha (τ n)]
        ring
      exact (memLp_congr_ae hE).mpr ((asepFiniteRangeMarkedSupIntegratedL2 D μ G 0 (τ n)).sub (hL' (τ n)).choose)
    have H:=asepFiniteRangeMarkedPhysicalSubTimeApproximation D hD ρ hρ hρ1 p hp hpos k V g hg u M hR hMass hDef hU hL' τ hτ
    have Htail:=actualPalmDiffusiveSubTimeTail μ Z hZ H ε hε
    let N:=fun n:ℕ=>(n+1)^10-1
    have HN:=actualPalmTaggedProxyHorizonSubsequence
    dsimp only at HN
    have Hcomp:=Htail.comp HN.1
    change Tendsto (fun n=>μ {a|ε*Real.sqrt (actualPalmMarkedKVTime (N n):ℝ)< |Z (N n) a| }) atTop (𝓝 0) at Hcomp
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

#print axioms asepFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison
end
end ASEPTwoPin
