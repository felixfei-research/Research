import ASEPFiniteRangeMarkedEnvFiniteTimeReversal
import ASEPActualPalmMarkedEnvIntervalReversal
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000


def asepFiniteRangeMarkedEnvIntervalPath (D:Finset Site) (r:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ActualPalmIntervalPath r:=
  fun k=>asepFiniteRangeMarkedEnvRegularization D a k.1.val k.2

def asepFiniteRangeMarkedEnvReversedIntervalPath (D:Finset Site) (r:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ActualPalmIntervalPath r:=
  fun k=>asepFiniteRangeMarkedEnvRegularization D a (r-k.1.val) k.2

theorem asepFiniteRangeMarkedEnvIntervalPathMeasurable (D:Finset Site) (r:NNReal):Measurable (asepFiniteRangeMarkedEnvIntervalPath D r):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D k.1.val)

theorem asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable (D:Finset Site) (r:NNReal):Measurable (asepFiniteRangeMarkedEnvReversedIntervalPath D r):=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (asepFiniteRangeMarkedEnvRegularizationMeasurable D (r-k.1.val))

theorem asepFiniteRangeMarkedEnvIntervalTimeReversal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (r:NNReal):
    Measure.map (asepFiniteRangeMarkedEnvReversedIntervalPath D r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    Measure.map (asepFiniteRangeMarkedEnvIntervalPath D r)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let g:=asepFiniteRangeMarkedEnvReversedIntervalPath D r
  let h:=asepFiniteRangeMarkedEnvIntervalPath D r
  have hg:Measurable g:=asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable D r
  have hh:Measurable h:=asepFiniteRangeMarkedEnvIntervalPathMeasurable D r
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
  let G:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin (n+1))=>asepFiniteRangeMarkedEnvRegularization D a (r-τ i)
  let H:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin (n+1))=>asepFiniteRangeMarkedEnvRegularization D a (τ i)
  have hG:Measurable G:=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedEnvRegularizationMeasurable D _
  have hH:Measurable H:=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedEnvRegularizationMeasurable D _
  have hAmeas:MeasurableSet A:=actualBoolCylinderSetMeasurable ⟨V,hV⟩
  have eG:∀a,g a∈A ↔ C (G a)∈A:=by
    intro a
    apply hV
    intro k hk
    have hm:k.1.val∈S:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    let b:ActualPalmNonnegPath:=fun z=>asepFiniteRangeMarkedEnvRegularization D a (r-z.1) z.2
    exact (actualPalmNonnegFillExact S hS b (k.1.val,k.2) hm).symm
  have eH:∀a,h a∈A ↔ C (H a)∈A:=by
    intro a
    apply hV
    intro k hk
    have hm:k.1.val∈S:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)
    let b:ActualPalmNonnegPath:=fun z=>asepFiniteRangeMarkedEnvRegularization D a z.1 z.2
    exact (actualPalmNonnegFillExact S hS b (k.1.val,k.2) hm).symm
  rw [Measure.map_apply hg hAmeas,Measure.map_apply hh hAmeas]
  rw [show g ⁻¹' A=G ⁻¹' (C ⁻¹' A) from by ext a;exact eG a,
    show h ⁻¹' A=H ⁻¹' (C ⁻¹' A) from by ext a;exact eH a]
  rw [←Measure.map_apply hG (hAmeas.preimage hC),←Measure.map_apply hH (hAmeas.preimage hC)]
  have he:Measure.map G μ=Measure.map H ν:=asepFiniteRangeMarkedEnvRegularizedReversedFiniteGrid D hD hSym ρ hρ hρ1 p hp hpos n τ
    (actualPalmMarkedTimeGrid S hS).strictMono r hτ
  rw [he]

#print axioms asepFiniteRangeMarkedEnvIntervalPathMeasurable
#print axioms asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable
#print axioms asepFiniteRangeMarkedEnvIntervalTimeReversal
end
end ASEPTwoPin
