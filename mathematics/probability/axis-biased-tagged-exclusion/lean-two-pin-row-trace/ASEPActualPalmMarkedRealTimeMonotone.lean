import ASEPActualPalmMarkedTwoGridMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRealTimeTwoStrictGrid (s t:NNReal) (hst:s<t):
    ∀ (S:Finset NNReal) (hS:S={s,t}) (hn:S.Nonempty) (nEq:actualPalmMarkedTimeSize S=1),
      actualPalmMarkedTimeGrid S hn ⟨0,by omega⟩=s ∧
      actualPalmMarkedTimeGrid S hn ⟨1,by omega⟩=t:=by
  intro S hS hn nEq
  let i:Fin (actualPalmMarkedTimeSize S+1):=⟨0,by omega⟩
  let j:Fin (actualPalmMarkedTimeSize S+1):=⟨1,by omega⟩
  have hi:actualPalmMarkedTimeGrid S hn i∈S:=Finset.orderEmbOfFin_mem S _ _
  have hj:actualPalmMarkedTimeGrid S hn j∈S:=Finset.orderEmbOfFin_mem S _ _
  have hij:actualPalmMarkedTimeGrid S hn i<actualPalmMarkedTimeGrid S hn j:=(actualPalmMarkedTimeGrid S hn).strictMono (by change 0<1; decide)
  have hi' : actualPalmMarkedTimeGrid S hn i∈({s,t}:Finset NNReal):= (congrArg (fun X:Finset NNReal=>actualPalmMarkedTimeGrid S hn i∈X) hS) ▸ hi
  have hj' : actualPalmMarkedTimeGrid S hn j∈({s,t}:Finset NNReal):= (congrArg (fun X:Finset NNReal=>actualPalmMarkedTimeGrid S hn j∈X) hS) ▸ hj
  clear hi hj
  rw [Finset.mem_insert,Finset.mem_singleton] at hi' hj'
  rcases hi' with hi|hi <;> rcases hj' with hj|hj
  · rw [hi,hj] at hij; exact False.elim (lt_irrefl _ hij)
  · exact ⟨hi,hj⟩
  · rw [hi,hj] at hij; exact False.elim (lt_asymm hst hij)
  · rw [hi,hj] at hij; exact False.elim (lt_irrefl _ hij)

theorem actualPalmMarkedRealTimeCountUpAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐ a ∂ actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      (actualPalmMarkedPathState a s).2≤(actualPalmMarkedPathState a t).2:=by
  by_cases h:s=t
  · subst t;exact ae_of_all _ fun _=>le_rfl
  let S:Finset NNReal:={s,t}
  have hS:S.Nonempty:=⟨s,Finset.mem_insert_self _ _⟩
  have hn:actualPalmMarkedTimeSize S=1:=by simp [actualPalmMarkedTimeSize,S,h]
  have H:=actualPalmMarkedRealTimeDecodedGridLaw ρ hρ hρ1 p hp S hS
  let i:Fin (actualPalmMarkedTimeSize S+1):=⟨0,by omega⟩
  let j:Fin (actualPalmMarkedTimeSize S+1):=⟨1,by omega⟩
  have hij:=actualPalmMarkedRealTimeTwoStrictGrid s t (lt_of_le_of_ne hst h) S rfl hS hn
  let A:Set (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState):={a|(a i).2≤(a j).2}
  have hm:MeasurableSet A:=by
    change MeasurableSet ((fun a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState=>(a i,a j)) ⁻¹' {z:ActualPalmMarkedState×ActualPalmMarkedState|z.1.2≤z.2.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) actualPalmMarkedCountOrderMeasurable
  have hf:Measurable (fun a:ActualPalmMarkedRealTimePath=>fun k=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS k)):=measurable_pi_lambda _ fun k=>actualPalmMarkedPathStateMeasurable _
  have H':=congrArg (fun μ:Measure (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState)=>μ A) H
  change (Measure.map _ (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)) A=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS A at H'
  rw [Measure.map_apply hf hm] at H'
  have hm':IsProbabilityMeasure (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have Hmass:actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS A=1:=by
    unfold A i j actualPalmMarkedTimeSetLaw
    have aux (n:ℕ) (hn:n=1) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
        actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ {a|(a ⟨0,by omega⟩).2≤(a ⟨1,by omega⟩).2}=1:=by
      subst n
      exact actualPalmMarkedTwoGridCountsUp ρ hρ hρ1 p hp τ hτ
    exact aux _ hn _ _
  rw [Hmass] at H'
  have HE:(fun a:ActualPalmMarkedRealTimePath=>fun k=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS k)) ⁻¹' A=
      {a|(actualPalmMarkedPathState a s).2≤(actualPalmMarkedPathState a t).2}:=by
    ext a
    change (actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i)).2≤(actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS j)).2↔_
    rw [hij.1,hij.2];rfl
  rw [HE] at H'
  haveI:=hm'
  exact (ae_iff_prob_eq_one (measurableSet_setOf.mp (HE ▸ hm.preimage hf))).2 H'

#print axioms actualPalmMarkedRealTimeTwoStrictGrid
#print axioms actualPalmMarkedRealTimeCountUpAE
end
end ASEPTwoPin
