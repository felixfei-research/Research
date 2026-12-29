import ASEPActualPalmRealTimeMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRealTimeOrderedGrid (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:StrictMono τ):
    Measure.map (fun a:ActualPalmRealTimePath=>fun i x=>a (τ i,x)) (actualPalmRealTimeMeasure ρ hρ hρ1 p hp)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone:=by
  let S:=Finset.univ.image τ
  have hS:S.Nonempty:=⟨τ 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  have hcard:S.card=n+1:=by
    unfold S
    rw [Finset.card_image_of_injective _ hτ.injective,Finset.card_univ,Fintype.card_fin]
  have hsize:actualPalmTimeSize S=n:=by unfold actualPalmTimeSize;omega
  let e:Fin (n+1)↪o Fin (actualPalmTimeSize S+1):=
    OrderEmbedding.ofStrictMono
      (fun i=>(actualPalmTimeIso S hS).symm ⟨τ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
      (by
        intro i j hij
        apply (actualPalmTimeIso S hS).symm.strictMono
        exact hτ hij)
  have he:∀i,actualPalmTimeGrid S hS (e i)=τ i:=by
    intro i
    rw [actualPalmTimeGridIso]
    change ((actualPalmTimeIso S hS) ((actualPalmTimeIso S hS).symm ⟨τ i,_⟩)).val=_
    rw [OrderIso.apply_symm_apply]
  have hf:(fun a:ActualPalmRealTimePath=>fun i x=>a (τ i,x))=
      (fun b:Fin (actualPalmTimeSize S+1)→ActualPalmConfig=>b∘e)∘actualPalmRealTimeRestrict S hS:=by
    funext a i x
    change a (τ i,x)=a (actualPalmTimeGrid S hS (e i),x)
    rw [he]
  have hm:Measurable (fun b:Fin (actualPalmTimeSize S+1)→ActualPalmConfig=>b∘e):=measurable_pi_lambda _ fun i=>measurable_pi_apply _
  rw [hf,←Measure.map_map hm (actualPalmRealTimeRestrictMeasurable S hS),actualPalmRealTimeGridLaw,actualPalmTimeSetLaw,actualPalmGridRestrict]
  congr 1
  funext i
  exact he i

#print axioms actualPalmRealTimeOrderedGrid
end
end ASEPTwoPin
