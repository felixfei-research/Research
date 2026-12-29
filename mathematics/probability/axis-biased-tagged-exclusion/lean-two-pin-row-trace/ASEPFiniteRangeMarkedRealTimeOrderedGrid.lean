import ASEPFiniteRangeMarkedCountSemigroupTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRealTimeOrderedGrid (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (τ i)) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let S:=Finset.univ.image τ
  have hS:S.Nonempty:=⟨τ 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  have hcard:S.card=n+1:=by
    unfold S
    rw [Finset.card_image_of_injective _ hτ.injective,Finset.card_univ,Fintype.card_fin]
  have hsize:actualPalmMarkedTimeSize S=n:=by unfold actualPalmMarkedTimeSize;omega
  let e:Fin (n+1)↪o Fin (actualPalmMarkedTimeSize S+1):=
    OrderEmbedding.ofStrictMono
      (fun i=>(actualPalmMarkedTimeIso S hS).symm ⟨τ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
      (by
        intro i j hij
        apply (actualPalmMarkedTimeIso S hS).symm.strictMono
        exact hτ hij)
  have he:∀i,actualPalmMarkedTimeGrid S hS (e i)=τ i:=by
    intro i
    rw [actualPalmMarkedTimeGridIso]
    change ((actualPalmMarkedTimeIso S hS) ((actualPalmMarkedTimeIso S hS).symm ⟨τ i,_⟩)).val=_
    rw [OrderIso.apply_symm_apply]
  have hf:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (τ i))=
      (fun b:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>b∘e)∘(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i)):=by
    funext a i
    change asepFiniteRangeMarkedPathState D a (τ i)=asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS (e i))
    rw [he]
  have hm:Measurable (fun b:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>b∘e):=measurable_pi_lambda _ fun i=>measurable_pi_apply _
  rw [hf,←Measure.map_map hm (measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _),asepFiniteRangeMarkedRealTimeDecodedGridLaw D,asepFiniteRangeMarkedTimeSetLaw,asepFiniteRangeMarkedGridRestrict D]
  congr 1
  funext i
  exact he i

#print axioms asepFiniteRangeMarkedRealTimeOrderedGrid
end
end ASEPTwoPin
