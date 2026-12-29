import ASEPFiniteRangeMarkedCountCadlagLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRealTimeStateMarginal (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedPathState D a t)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp t t.2:=by
  let S:Finset NNReal:={t}
  have hS:S.Nonempty:=Finset.singleton_nonempty _
  have hsize:actualPalmMarkedTimeSize S=0:=by simp [actualPalmMarkedTimeSize,S]
  let i:Fin (actualPalmMarkedTimeSize S+1):=0
  have hi:actualPalmMarkedTimeGrid S hS i=t:=Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem S (actualPalmMarkedTimeCard S hS) i)
  have he:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedPathState D a t)=
      (fun h:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>h i)∘
        (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun k=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS k)):=by
    funext a
    change asepFiniteRangeMarkedPathState D a t=asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i)
    rw [hi]
  rw [he,←Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda _ fun k=>asepFiniteRangeMarkedPathStateMeasurable D _),asepFiniteRangeMarkedRealTimeDecodedGridLaw D]
  unfold asepFiniteRangeMarkedTimeSetLaw i
  have H (n:ℕ) (hn:n=0) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
      Measure.map (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h 0) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ)=
      asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (τ 0) (τ 0).2:=by
    subst n
    have hm:Measurable (fun u:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>u):=measurable_pi_lambda _ fun _=>measurable_id
    have hr:Measurable (fun h:Fin 1→(ASEPFiniteRangeMarkedState D)=>h 0):=measurable_pi_apply _
    rw [asepFiniteRangeMarkedFiniteGridLaw,Measure.map_map hr hm]
    exact Measure.map_id
  rw [H _ hsize _ _]
  congr 1
  exact_mod_cast hi

theorem asepFiniteRangeMarkedCountInitialZeroAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,asepFiniteRangeMarkedCountRegularization D a 0=0:=by
  have H:=asepFiniteRangeMarkedRealTimeStateMarginal D ρ hρ hρ1 p hp 0
  change Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedPathState D a 0) _=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp 0 (by norm_num) at H
  rw [asepFiniteRangeMarkedInitialAtZero D] at H
  let A:Set (ASEPFiniteRangeMarkedState D):={u|u.2=0}
  have hm:MeasurableSet A:=measurable_snd (measurableSet_singleton _)
  have hA:asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1 A=1:=by
    unfold asepFiniteRangeMarkedInitialMeasure
    have hf:Measurable (fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)):=measurable_id.prodMk measurable_const
    rw [Measure.map_apply hf hm]
    have he:(fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)) ⁻¹' A=univ:=by ext η; simp [A];rfl
    rw [he]
    haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
    exact measure_univ
  have H':=congrArg (fun μ:Measure (ASEPFiniteRangeMarkedState D)=>μ A) H
  change (Measure.map _ (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) A=asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1 A at H'
  rw [Measure.map_apply (asepFiniteRangeMarkedPathStateMeasurable D 0) hm,hA] at H'
  haveI:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have h:∀ᵐ a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,(asepFiniteRangeMarkedPathState D a 0).2=0:=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp (hm.preimage (asepFiniteRangeMarkedPathStateMeasurable D 0)))).2 H'
  filter_upwards [h,asepFiniteRangeMarkedCountRegularizationModification D ρ hρ hρ1 p hp 0] with a ha hb
  exact hb.trans ha

#print axioms asepFiniteRangeMarkedRealTimeStateMarginal
#print axioms asepFiniteRangeMarkedCountInitialZeroAE
end
end ASEPTwoPin
