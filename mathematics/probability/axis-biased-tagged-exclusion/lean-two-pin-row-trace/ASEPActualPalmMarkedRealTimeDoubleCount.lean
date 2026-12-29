import ASEPActualPalmMarkedTwoGridDoubleCount
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRealTimeDoubleCountBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t) (hsmall:(8*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp {a|actualPalmCountTotal (actualPalmMarkedPathState a s).2+2≤actualPalmCountTotal (actualPalmMarkedPathState a t).2}≤
      ENNReal.ofReal (2*((8*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ)))^2):=by
  by_cases h:s=t
  · subst t;simp
  let S:Finset NNReal:={s,t}
  have hS:S.Nonempty:=⟨s,Finset.mem_insert_self _ _⟩
  have hn:actualPalmMarkedTimeSize S=1:=by simp [actualPalmMarkedTimeSize,S,h]
  have H:=actualPalmMarkedRealTimeDecodedGridLaw ρ hρ hρ1 p hp S hS
  let i:Fin (actualPalmMarkedTimeSize S+1):=⟨0,by omega⟩
  let j:Fin (actualPalmMarkedTimeSize S+1):=⟨1,by omega⟩
  have hij:=actualPalmMarkedRealTimeTwoStrictGrid s t (lt_of_le_of_ne hst h) S rfl hS hn
  let A:Set (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState):={a|actualPalmCountTotal (a i).2+2≤actualPalmCountTotal (a j).2}
  have hm:MeasurableSet A:=by
    change MeasurableSet ((fun a:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState=>(a i,a j)) ⁻¹' {z:ActualPalmMarkedState×ActualPalmMarkedState|actualPalmCountTotal z.1.2+2≤actualPalmCountTotal z.2.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) actualPalmMarkedDoubleCountMeasurable
  have hf:Measurable (fun a:ActualPalmMarkedRealTimePath=>fun k=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS k)):=measurable_pi_lambda _ fun k=>actualPalmMarkedPathStateMeasurable _
  have H':=congrArg (fun μ:Measure (Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState)=>μ A) H
  change (Measure.map _ (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)) A=actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS A at H'
  rw [Measure.map_apply hf hm] at H'
  have Hmass:actualPalmMarkedTimeSetLaw ρ hρ hρ1 p hp S hS A≤
      ENNReal.ofReal (2*((8*(∑k:Fin 4,p k))*((actualPalmMarkedTimeGrid S hS j:ℝ)-(actualPalmMarkedTimeGrid S hS i:ℝ)))^2):=by
    unfold A i j actualPalmMarkedTimeSetLaw
    have aux (n:ℕ) (hn:n=1) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ)
        (hsm:(8*(∑i:Fin 4,p i))*((τ ⟨1,by omega⟩:ℝ)-(τ ⟨0,by omega⟩:ℝ))≤1/2):
        actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ {a|actualPalmCountTotal (a ⟨0,by omega⟩).2+2≤actualPalmCountTotal (a ⟨1,by omega⟩).2}≤
           ENNReal.ofReal (2*((8*(∑k:Fin 4,p k))*((τ ⟨1,by omega⟩:ℝ)-(τ ⟨0,by omega⟩:ℝ)))^2):=by
      subst n
      exact actualPalmMarkedTwoGridDoubleCountBound ρ hρ hρ1 p hp τ hτ hsm
    apply aux _ hn _ _
    rwa [hij.1,hij.2]
  have HE:(fun a:ActualPalmMarkedRealTimePath=>fun k=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS k)) ⁻¹' A=
      {a|actualPalmCountTotal (actualPalmMarkedPathState a s).2+2≤actualPalmCountTotal (actualPalmMarkedPathState a t).2}:=by
    ext a
    change actualPalmCountTotal (actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i)).2+2≤actualPalmCountTotal (actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS j)).2↔_
    rw [hij.1,hij.2];rfl
  rw [HE] at H'
  rw [H']
  exact Hmass.trans_eq (by rw [hij.1,hij.2])

#print axioms actualPalmMarkedRealTimeDoubleCountBound
end
end ASEPTwoPin
