import ASEPActualPalmMarkedEnvFiniteTimeReversal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

abbrev ActualPalmIntervalPath (r:NNReal):=({t:NNReal//t≤r}×Site)→Bool

def actualPalmMarkedEnvIntervalPath (r:NNReal) (a:ActualPalmMarkedRealTimePath):ActualPalmIntervalPath r:=
  fun k=>actualPalmMarkedEnvRegularization a k.1.val k.2

def actualPalmMarkedEnvReversedIntervalPath (r:NNReal) (a:ActualPalmMarkedRealTimePath):ActualPalmIntervalPath r:=
  fun k=>actualPalmMarkedEnvRegularization a (r-k.1.val) k.2

theorem actualPalmMarkedEnvIntervalPathMeasurable (r:NNReal):Measurable (actualPalmMarkedEnvIntervalPath r):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (actualPalmMarkedEnvRegularizationMeasurable k.1.val)

theorem actualPalmMarkedEnvReversedIntervalPathMeasurable (r:NNReal):Measurable (actualPalmMarkedEnvReversedIntervalPath r):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (actualPalmMarkedEnvRegularizationMeasurable (r-k.1.val))

theorem actualPalmMarkedEnvIntervalTimeReversal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (r:NNReal):
    Measure.map (actualPalmMarkedEnvReversedIntervalPath r) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    Measure.map (actualPalmMarkedEnvIntervalPath r)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let g:=actualPalmMarkedEnvReversedIntervalPath r
  let h:=actualPalmMarkedEnvIntervalPath r
  have hg:Measurable g:=actualPalmMarkedEnvReversedIntervalPathMeasurable r
  have hh:Measurable h:=actualPalmMarkedEnvIntervalPathMeasurable r
  haveI:IsProbabilityMeasure (Measure.map g μ):=⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change Measure.map g μ=Measure.map h ν
  apply actualBoolProbabilityMeasureExt
  intro A hA
  obtain ⟨V,hV⟩:=hA
  let S:Finset NNReal:=insert 0 (V.image (fun k=>k.1.val))
  have hS:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  let n:=actualPalmMarkedTimeSize S
  let τ:=actualPalmMarkedTimeGrid S hS
  have hτ:∀i,τ i≤r:=by
    intro i
    have hm:(τ i)∈S:=((actualPalmMarkedTimeIso S hS) i).property
    have H:∀x∈S,x≤r:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact zero_le _
      · obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hx
        exact k.1.property
    exact H _ hm
  let C:=fun a:Fin (n+1)→ActualPalmConfig=>fun (k:{t:NNReal//t≤r}×Site)=>actualPalmNonnegFill S hS a (k.1.val,k.2)
  have hC:Measurable C:=measurable_pi_lambda _ fun k=>(measurable_pi_apply (k.1.val,k.2)).comp (actualPalmNonnegFillMeasurable S hS)
  let G:=fun a:ActualPalmMarkedRealTimePath=>fun (i:Fin (n+1))=>actualPalmMarkedEnvRegularization a (r-τ i)
  let H:=fun a:ActualPalmMarkedRealTimePath=>fun (i:Fin (n+1))=>actualPalmMarkedEnvRegularization a (τ i)
  have hG:Measurable G:=measurable_pi_lambda _ fun i=>actualPalmMarkedEnvRegularizationMeasurable _
  have hH:Measurable H:=measurable_pi_lambda _ fun i=>actualPalmMarkedEnvRegularizationMeasurable _
  have hAmeas:MeasurableSet A:=actualBoolCylinderSetMeasurable ⟨V,hV⟩
  have eG:∀a,g a∈A ↔ C (G a)∈A:=by
    intro a
    apply hV
    intro k hk
    have hm:k.1.val∈S:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    let b:ActualPalmNonnegPath:=fun z=>actualPalmMarkedEnvRegularization a (r-z.1) z.2
    exact (actualPalmNonnegFillExact S hS b (k.1.val,k.2) hm).symm
  have eH:∀a,h a∈A ↔ C (H a)∈A:=by
    intro a
    apply hV
    intro k hk
    have hm:k.1.val∈S:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    let b:ActualPalmNonnegPath:=fun z=>actualPalmMarkedEnvRegularization a z.1 z.2
    exact (actualPalmNonnegFillExact S hS b (k.1.val,k.2) hm).symm
  rw [Measure.map_apply hg hAmeas,Measure.map_apply hh hAmeas]
  rw [show g ⁻¹' A=G ⁻¹' (C ⁻¹' A) from by ext a;exact eG a,
    show h ⁻¹' A=H ⁻¹' (C ⁻¹' A) from by ext a;exact eH a]
  rw [←Measure.map_apply hG (hAmeas.preimage hC),←Measure.map_apply hH (hAmeas.preimage hC)]
  have he:Measure.map G μ=Measure.map H ν:=actualPalmMarkedEnvRegularizedReversedFiniteGrid ρ hρ hρ1 p hp hpos n τ
    (actualPalmMarkedTimeGrid S hS).strictMono r hτ
  rw [he]

#print axioms actualPalmMarkedEnvIntervalPathMeasurable
#print axioms actualPalmMarkedEnvReversedIntervalPathMeasurable
#print axioms actualPalmMarkedEnvIntervalTimeReversal
end
end ASEPTwoPin
