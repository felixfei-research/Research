import ASEPFiniteRangeMarkedTwoGridJumpBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRealTimeCountChangeBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp {a|(asepFiniteRangeMarkedPathState D a s).2≠(asepFiniteRangeMarkedPathState D a t).2}≤
      ENNReal.ofReal ((∑i∈D,p i)*((t:ℝ)-(s:ℝ))):=by
  by_cases h:s=t
  · subst t;simp
  let S:Finset NNReal:={s,t}
  have hS:S.Nonempty:=⟨s,Finset.mem_insert_self _ _⟩
  have hn:actualPalmMarkedTimeSize S=1:=by simp [actualPalmMarkedTimeSize,S,h]
  have H:=asepFiniteRangeMarkedRealTimeDecodedGridLaw D ρ hρ hρ1 p hp S hS
  let i:Fin (actualPalmMarkedTimeSize S+1):=⟨0,by omega⟩
  let j:Fin (actualPalmMarkedTimeSize S+1):=⟨1,by omega⟩
  have hij:=actualPalmMarkedRealTimeTwoStrictGrid s t (lt_of_le_of_ne hst h) S rfl hS hn
  let A:Set (Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)):={a|(a i).2≠(a j).2}
  have hm:MeasurableSet A:=by
    change MeasurableSet ((fun a:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>(a i,a j)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2≠z.2.2})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (asepFiniteRangeMarkedCountChangeMeasurable D)
  have hf:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun k=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS k)):=measurable_pi_lambda _ fun k=>asepFiniteRangeMarkedPathStateMeasurable D _
  have H':=congrArg (fun μ:Measure (Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D))=>μ A) H
  change (Measure.map _ (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) A=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS A at H'
  rw [Measure.map_apply hf hm] at H'
  have Hmass:asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS A≤
      ENNReal.ofReal ((∑k∈D,p k)*((actualPalmMarkedTimeGrid S hS j:ℝ)-(actualPalmMarkedTimeGrid S hS i:ℝ))):=by
    unfold A i j asepFiniteRangeMarkedTimeSetLaw
    have aux (n:ℕ) (hn:n=1) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
        asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ {a|(a ⟨0,by omega⟩).2≠(a ⟨1,by omega⟩).2}≤
           ENNReal.ofReal ((∑k∈D,p k)*((τ ⟨1,by omega⟩:ℝ)-(τ ⟨0,by omega⟩:ℝ))):=by
      subst n
      exact asepFiniteRangeMarkedTwoGridCountChangeBound D ρ hρ hρ1 p hp τ hτ
    exact aux _ hn _ _
  have HE:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun k=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS k)) ⁻¹' A=
      {a|(asepFiniteRangeMarkedPathState D a s).2≠(asepFiniteRangeMarkedPathState D a t).2}:=by
    ext a
    change (asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i)).2≠(asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS j)).2↔_
    rw [hij.1,hij.2];rfl
  rw [HE] at H'
  rw [H']
  exact Hmass.trans_eq (by rw [hij.1,hij.2])

#print axioms asepFiniteRangeMarkedRealTimeCountChangeBound
end
end ASEPTwoPin
