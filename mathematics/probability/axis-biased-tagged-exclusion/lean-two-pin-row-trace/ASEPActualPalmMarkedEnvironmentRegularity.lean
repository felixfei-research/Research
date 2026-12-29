import ASEPActualPalmMarkedEnvironmentPathLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmNonnegClamp (a:ActualPalmNonnegPath):ActualPalmRealTimePath:=
  fun k=>a (k.1.toNNReal,k.2)

theorem actualPalmNonnegClampMeasurable:Measurable actualPalmNonnegClamp:=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def actualPalmMarkedClampedEnv (a:ActualPalmMarkedRealTimePath):ActualPalmRealTimePath:=
  actualPalmNonnegClamp (actualPalmMarkedEnvPath a)

theorem actualPalmMarkedClampedEnvMeasurable:Measurable actualPalmMarkedClampedEnv:=
  actualPalmNonnegClampMeasurable.comp actualPalmMarkedEnvPathMeasurable

theorem actualPalmMarkedClampedEnvLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    Measure.map actualPalmMarkedClampedEnv (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    Measure.map (actualPalmNonnegClamp∘actualPalmNonnegPathRestrict) (actualPalmRealTimeMeasure ρ hρ hρ1 p hp):=by
  change Measure.map (actualPalmNonnegClamp∘actualPalmMarkedEnvPath) _ = _
  rw [←Measure.map_map actualPalmNonnegClampMeasurable actualPalmMarkedEnvPathMeasurable,
    actualPalmMarkedEnvPathLaw,Measure.map_map actualPalmNonnegClampMeasurable actualPalmNonnegPathRestrictMeasurable]

theorem actualPalmMarkedEnvRatVariationExpected (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (x:Site):
    ∃C:ℝ,0≤C∧∀N:ℕ,∀S:Finset ℚ,
      (∫⁻a,actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)≤ENNReal.ofReal (C*N):=by
  obtain ⟨C,hC,H⟩:=actualPalmRealTimeVariationBound ρ hρ hρ1 p hp hpos x
  refine ⟨C,hC,fun N S=>?_⟩
  rw [←lintegral_map (actualPalmRatVariationMeasurable N S x) actualPalmMarkedClampedEnvMeasurable,
    actualPalmMarkedClampedEnvLaw,lintegral_map (actualPalmRatVariationMeasurable N S x) (actualPalmNonnegClampMeasurable.comp actualPalmNonnegPathRestrictMeasurable)]
  let s:=actualPalmBoundedRatTimes N S
  let hs:=actualPalmBoundedRatTimesNonempty N S
  let n:=actualPalmTimeSize s
  let τ:=actualPalmTimeGrid s hs
  let τ':Fin (n+1)→ℝ:=fun i=>(τ i).toNNReal
  have hτ':Monotone τ':=fun i j h=>by exact_mod_cast Real.toNNReal_mono (τ.monotone h)
  have h1:(τ (Fin.last n))≤(N:ℝ):=(actualPalmBoundedRatTimesBound N S _ (Finset.orderEmbOfFin_mem s _ _)).2
  have h1':τ' (Fin.last n)≤(N:ℝ):=by
    change ((τ (Fin.last n)).toNNReal:ℝ)≤_
    rw [Real.coe_toNNReal]
    · exact h1
    · have H0:0∈s:=Finset.mem_insert_self _ _
      let i:Fin (n+1):=(actualPalmTimeIso s hs).symm ⟨0,H0⟩
      have hi:τ i=0:=by rw [actualPalmTimeGridIso,OrderIso.apply_symm_apply]
      rw [←hi]
      exact τ.monotone (Fin.le_last i)
  have h0':0≤τ' 0:=(Real.toNNReal (τ 0)).2
  change (∫⁻a,actualBoolFiniteVariation n (fun i=>a (τ' i,x)) ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp)≤_
  exact (H n τ' hτ').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hC))

theorem actualPalmMarkedEnvRatVariationFiniteAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀N:ℕ,∀x:Site,(⨆S:Finset ℚ,actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a))<⊤:=by
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro x
  obtain ⟨C,hC,H⟩:=actualPalmMarkedEnvRatVariationExpected ρ hρ hρ1 p hp hpos x
  have hm:∀S:Finset ℚ,Measurable (fun a=>actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a)):=fun S=>(actualPalmRatVariationMeasurable N S x).comp actualPalmMarkedClampedEnvMeasurable
  have hd:Directed (·≤·) (fun S:Finset ℚ=>fun a=>actualPalmRatVariation N S x (actualPalmMarkedClampedEnv a)):=by
    intro S T
    refine ⟨S∪T,fun a=>actualPalmRatVariationMono N S _ Finset.subset_union_left x _,fun a=>actualPalmRatVariationMono N T _ Finset.subset_union_right x _⟩
  apply ae_lt_top (Measurable.iSup hm)
  rw [lintegral_iSup_directed (fun S=>(hm S).aemeasurable) hd]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le (H N))

def actualPalmMarkedEnvRegularization (a:ActualPalmMarkedRealTimePath) (t:NNReal):ActualPalmConfig:=
  fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) t x

theorem actualPalmMarkedEnvRegularizationMeasurable (t:NNReal):
    Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedEnvRegularization a t):=
  measurable_pi_lambda _ fun x=>(actualPalmRightValueMeasurable (t:ℝ) x).comp actualPalmMarkedClampedEnvMeasurable

theorem actualPalmMarkedEnvRegularizationAERealCadlag (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,
      Tendsto (fun v=>fun x:Site=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x) (𝓝[≥] t) (𝓝 (fun x=>actualPalmRightValue (actualPalmMarkedClampedEnv a) t x))∧
      ∃L:ActualPalmConfig,Tendsto (fun v=>fun x:Site=>actualPalmRightValue (actualPalmMarkedClampedEnv a) v x) (𝓝[<] t) (𝓝 L):=by
  filter_upwards [actualPalmMarkedEnvRatVariationFiniteAE ρ hρ hρ1 p hp hpos] with a ha
  exact fun t=>⟨actualPalmRightPathRightContinuous _ ha t,actualPalmRightPathHasLeftLimit _ ha t⟩

#print axioms actualPalmNonnegClampMeasurable
#print axioms actualPalmMarkedClampedEnvMeasurable
#print axioms actualPalmMarkedClampedEnvLaw
#print axioms actualPalmMarkedEnvRatVariationExpected
#print axioms actualPalmMarkedEnvRatVariationFiniteAE
#print axioms actualPalmMarkedEnvRegularizationMeasurable
#print axioms actualPalmMarkedEnvRegularizationAERealCadlag
end
end ASEPTwoPin
