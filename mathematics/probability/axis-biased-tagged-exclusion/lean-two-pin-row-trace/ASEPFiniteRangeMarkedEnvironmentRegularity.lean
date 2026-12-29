import ASEPFiniteRangeMarkedEnvironmentVariationBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvRatVariationExpected (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (x:Site):
    ∃C:ℝ,0≤C∧∀N:ℕ,∀S:Finset ℚ,
      (∫⁻a,actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤ENNReal.ofReal (C*N):=by
  let C:=32*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  refine ⟨2*C,by positivity,fun N S=>?_⟩
  let s:=actualPalmBoundedRatTimes N S
  let hs:=actualPalmBoundedRatTimesNonempty N S
  let n:=actualPalmTimeSize s
  let τ:=actualPalmTimeGrid s hs
  have h1:(τ (Fin.last n))≤(N:ℝ):=(actualPalmBoundedRatTimesBound N S _ (Finset.orderEmbOfFin_mem s _ _)).2
  have h0:-(N:ℝ)≤τ 0:=(actualPalmBoundedRatTimesBound N S _ (Finset.orderEmbOfFin_mem s _ _)).1
  change (∫⁻a,actualBoolFiniteVariation n (fun i=>asepFiniteRangeMarkedClampedEnv D a (τ i,x)) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤_
  exact (asepFiniteRangeMarkedClampedVariationBound D ρ hρ hρ1 p hp x n τ τ.monotone).trans
    (ENNReal.ofReal_le_ofReal (by have H:=mul_le_mul_of_nonneg_left (show τ (Fin.last n)-τ 0≤2*(N:ℝ) by linarith) hC; linarith))

theorem asepFiniteRangeMarkedEnvRatVariationFiniteAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a))<⊤:=by
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro x
  obtain ⟨C,hC,H⟩:=asepFiniteRangeMarkedEnvRatVariationExpected D ρ hρ hρ1 p hp x
  have hm:∀S:Finset ℚ,Measurable (fun a=>actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a)):=fun S=>(actualPalmRatVariationMeasurable N S x).comp (asepFiniteRangeMarkedClampedEnvMeasurable D)
  have hd:Directed (·≤·) (fun S:Finset ℚ=>fun a=>actualPalmRatVariation N S x (asepFiniteRangeMarkedClampedEnv D a)):=by
    intro S T
    refine ⟨S∪T,fun a=>actualPalmRatVariationMono N S _ Finset.subset_union_left x _,fun a=>actualPalmRatVariationMono N T _ Finset.subset_union_right x _⟩
  apply ae_lt_top (Measurable.iSup hm)
  rw [lintegral_iSup_directed (fun S=>(hm S).aemeasurable) hd]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (H N))

def asepFiniteRangeMarkedEnvRegularization (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):ActualPalmConfig:=
  fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) t x

theorem asepFiniteRangeMarkedEnvRegularizationMeasurable (D:Finset Site) (t:NNReal):
    Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedEnvRegularization D a t):=
  measurable_pi_lambda _ fun x=>(actualPalmRightValueMeasurable (t:ℝ) x).comp (asepFiniteRangeMarkedClampedEnvMeasurable D)

theorem asepFiniteRangeMarkedEnvRegularizationAERealCadlag (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,
      Tendsto (fun v=>fun x:Site=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x) (𝓝[≥] t) (𝓝 (fun x=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) t x))∧
      ∃L:ActualPalmConfig,Tendsto (fun v=>fun x:Site=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x) (𝓝[<] t) (𝓝 L):=by
  filter_upwards [asepFiniteRangeMarkedEnvRatVariationFiniteAE D ρ hρ hρ1 p hp] with a ha
  exact fun t=>⟨actualPalmRightPathRightContinuous _ ha t,actualPalmRightPathHasLeftLimit _ ha t⟩

#print axioms asepFiniteRangeMarkedEnvRatVariationExpected
#print axioms asepFiniteRangeMarkedEnvRatVariationFiniteAE
#print axioms asepFiniteRangeMarkedEnvRegularizationMeasurable
#print axioms asepFiniteRangeMarkedEnvRegularizationAERealCadlag
end
end ASEPTwoPin
