import ASEPActualPalmMarkedFiniteGridEnvironment
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

abbrev ActualPalmNonnegPath:=(NNReal×Site)→Bool

def actualPalmMarkedEnvPath (a:ActualPalmMarkedRealTimePath):ActualPalmNonnegPath:=
  fun k=>(actualPalmMarkedPathState a k.1).1 k.2

def actualPalmNonnegPathRestrict (a:ActualPalmRealTimePath):ActualPalmNonnegPath:=
  fun k=>a (k.1,k.2)

theorem actualPalmMarkedEnvPathMeasurable:Measurable actualPalmMarkedEnvPath:=
  measurable_pi_lambda _ fun k=>(measurable_pi_apply k.2).comp (measurable_fst.comp (actualPalmMarkedPathStateMeasurable k.1))

theorem actualPalmNonnegPathRestrictMeasurable:Measurable actualPalmNonnegPathRestrict:=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

def actualPalmNonnegFill (S:Finset NNReal) (hS:S.Nonempty)
    (a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmConfig):ActualPalmNonnegPath:=
  fun k=>if h:k.1∈S then a ((actualPalmMarkedTimeIso S hS).symm ⟨k.1,h⟩) k.2 else false

theorem actualPalmNonnegFillMeasurable (S:Finset NNReal) (hS:S.Nonempty):Measurable (actualPalmNonnegFill S hS):=by
  apply measurable_pi_lambda
  intro k
  by_cases h:k.1∈S
  · simp [actualPalmNonnegFill,h]
    exact (measurable_pi_apply k.2).comp (measurable_pi_apply _)
  · simp [actualPalmNonnegFill,h]

theorem actualPalmNonnegFillExact (S:Finset NNReal) (hS:S.Nonempty) (a:ActualPalmNonnegPath) :
    ∀k:NNReal×Site,k.1∈S→
      actualPalmNonnegFill S hS (fun i x=>a (actualPalmMarkedTimeGrid S hS i,x)) k=a k:=by
  intro k hk
  unfold actualPalmNonnegFill
  rw [dif_pos hk]
  change a (actualPalmMarkedTimeGrid S hS ((actualPalmMarkedTimeIso S hS).symm ⟨k.1,hk⟩),k.2)=a k
  rw [actualPalmMarkedTimeGridIso,OrderIso.apply_symm_apply]

theorem actualPalmMarkedEnvPathLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    Measure.map actualPalmMarkedEnvPath (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      Measure.map actualPalmNonnegPathRestrict (actualPalmRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmRealTimeProbability ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure (Measure.map actualPalmMarkedEnvPath μ):=⟨by rw [Measure.map_apply actualPalmMarkedEnvPathMeasurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualBoolProbabilityMeasureExt
  intro A hA
  obtain ⟨V,hV⟩:=hA
  let S:Finset NNReal:=insert 0 (V.image Prod.fst)
  have hS:S.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  let f:=fun a:ActualPalmNonnegPath=>fun i x=>a (actualPalmMarkedTimeGrid S hS i,x)
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_lambda _ fun _=>measurable_pi_apply _
  let B:=actualPalmNonnegFill S hS ⁻¹' A
  have hB:MeasurableSet B:=(actualBoolCylinderSetMeasurable ⟨V,hV⟩).preimage (actualPalmNonnegFillMeasurable S hS)
  have he:f ⁻¹' B=A:=by
    ext a
    apply hV
    intro k hk
    exact actualPalmNonnegFillExact S hS a k (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
  have Hm:Measure.map (f∘actualPalmMarkedEnvPath) μ=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp (actualPalmMarkedTimeSize S) (fun i=>(actualPalmMarkedTimeGrid S hS i:ℝ))
        (fun i j h=>by exact_mod_cast (actualPalmMarkedTimeGrid S hS).monotone h):=by
    have H:=actualPalmMarkedRealTimeDecodedGridLaw ρ hρ hρ1 p hp S hS
    have H':=congrArg (Measure.map (actualPalmMarkedGridEnv (actualPalmMarkedTimeSize S))) H
    rw [Measure.map_map (actualPalmMarkedGridEnvMeasurable _) (measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _),actualPalmMarkedTimeSetLaw,actualPalmMarkedGridEnvironment] at H'
    exact H'
  have Hn:Measure.map (f∘actualPalmNonnegPathRestrict) ν=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp (actualPalmMarkedTimeSize S) (fun i=>(actualPalmMarkedTimeGrid S hS i:ℝ))
        (fun i j h=>by exact_mod_cast (actualPalmMarkedTimeGrid S hS).monotone h):=
    actualPalmRealTimeOrderedGrid ρ hρ hρ1 p hp _ _ (fun i j h=>by exact_mod_cast (actualPalmMarkedTimeGrid S hS).strictMono h)
  have H:=Hm.trans Hn.symm
  rw [←Measure.map_map hf actualPalmMarkedEnvPathMeasurable,←Measure.map_map hf actualPalmNonnegPathRestrictMeasurable] at H
  have H':=congrArg (fun m:Measure (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmConfig)=>m B) H
  change (Measure.map f (Measure.map actualPalmMarkedEnvPath μ)) B=(Measure.map f (Measure.map actualPalmNonnegPathRestrict ν)) B at H'
  rw [Measure.map_apply hf hB,Measure.map_apply hf hB,he] at H'
  exact H'

#print axioms actualPalmMarkedEnvPathMeasurable
#print axioms actualPalmNonnegPathRestrictMeasurable
#print axioms actualPalmNonnegFillMeasurable
#print axioms actualPalmNonnegFillExact
#print axioms actualPalmMarkedEnvPathLaw
end
end ASEPTwoPin
