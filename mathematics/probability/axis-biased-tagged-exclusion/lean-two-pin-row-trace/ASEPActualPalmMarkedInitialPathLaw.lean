import ASEPActualPalmMarkedCountCadlagLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRealTimeStateMarginal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    Measure.map (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedPathState a t)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=actualPalmMarkedInitialAt ρ hρ hρ1 p hp t t.2:=by
  let S:Finset NNReal:={t}
  have hS:S.Nonempty:=Finset.singleton_nonempty _
  have hsize:actualPalmMarkedTimeSize S=0:=by simp [actualPalmMarkedTimeSize,S]
  let i:Fin (actualPalmMarkedTimeSize S+1):=0
  have hi:actualPalmMarkedTimeGrid S hS i=t:=Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) i)
  have he:(fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedPathState a t)=
      (fun h:Fin (actualPalmMarkedTimeSize S+1)→ActualPalmMarkedState=>h i)∘
        (fun a:ActualPalmMarkedRealTimePath=>fun k=>actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS k)):=by
    funext a
    change actualPalmMarkedPathState a t=actualPalmMarkedPathState a (actualPalmMarkedTimeGrid S hS i)
    rw [hi]
  rw [he,←Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda _ fun k=>actualPalmMarkedPathStateMeasurable _),actualPalmMarkedRealTimeDecodedGridLaw]
  unfold actualPalmMarkedTimeSetLaw i
  have H (n:ℕ) (hn:n=0) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
      Measure.map (fun h:Fin (n+1)→ActualPalmMarkedState=>h 0) (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ)=
      actualPalmMarkedInitialAt ρ hρ hρ1 p hp (τ 0) (τ 0).2:=by
    subst n
    have hm:Measurable (fun u:ActualPalmMarkedState=>fun _:Fin 1=>u):=measurable_pi_lambda _ fun _=>measurable_id
    have hr:Measurable (fun h:Fin 1→ActualPalmMarkedState=>h 0):=measurable_pi_apply _
    rw [actualPalmMarkedFiniteGridLaw,Measure.map_map hr hm]
    exact Measure.map_id
  rw [H _ hsize _ _]
  congr 1
  exact_mod_cast hi

theorem actualPalmMarkedCountInitialZeroAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    ∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,actualPalmMarkedCountRegularization a 0=0:=by
  have H:=actualPalmMarkedRealTimeStateMarginal ρ hρ hρ1 p hp 0
  change Measure.map (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedPathState a 0) _=actualPalmMarkedInitialAt ρ hρ hρ1 p hp 0 (by norm_num) at H
  rw [actualPalmMarkedInitialAtZero] at H
  let A:Set ActualPalmMarkedState:={u|u.2=0}
  have hm:MeasurableSet A:=measurable_snd (measurableSet_singleton _)
  have hA:actualPalmMarkedInitialMeasure ρ hρ hρ1 A=1:=by
    unfold actualPalmMarkedInitialMeasure
    have hf:Measurable (fun η:ActualPalmConfig=>(η,fun _:Fin 4=>0)):=measurable_id.prodMk measurable_const
    rw [Measure.map_apply hf hm]
    have he:(fun η:ActualPalmConfig=>(η,fun _:Fin 4=>0)) ⁻¹' A=univ:=by ext η; simp [A];rfl
    rw [he]
    haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
    exact measure_univ
  have H':=congrArg (fun μ:Measure ActualPalmMarkedState=>μ A) H
  change (Measure.map _ (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)) A=actualPalmMarkedInitialMeasure ρ hρ hρ1 A at H'
  rw [Measure.map_apply (actualPalmMarkedPathStateMeasurable 0) hm,hA] at H'
  haveI:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have h:∀ᵐ a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,(actualPalmMarkedPathState a 0).2=0:=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp (hm.preimage (actualPalmMarkedPathStateMeasurable 0)))).2 H'
  filter_upwards [h,actualPalmMarkedCountRegularizationModification ρ hρ hρ1 p hp 0] with a ha hb
  exact hb.trans ha

#print axioms actualPalmMarkedRealTimeStateMarginal
#print axioms actualPalmMarkedCountInitialZeroAE
end
end ASEPTwoPin
