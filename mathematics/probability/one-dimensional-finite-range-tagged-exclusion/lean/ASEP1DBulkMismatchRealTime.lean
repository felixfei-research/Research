import ASEP1DBulkMismatchGrid
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkMismatch_realTimeBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t) (x:Site) (V:Finset Site) (hsmall:(8*(∑i∈D,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp {a|asepFiniteRangeMarkedPathState D a t∈bulkMismatch D x V (asepFiniteRangeMarkedPathState D a s)}≤
      ENNReal.ofReal (((8*(∑i∈D,p i))*((t:ℝ)-(s:ℝ)))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
  by_cases h:s=t
  · subst t;simp [bulkMismatch]
  let S:Finset NNReal:={s,t}
  have hS:S.Nonempty:=⟨s,Finset.mem_insert_self _ _⟩
  have hn:actualPalmMarkedTimeSize S=1:=by simp [actualPalmMarkedTimeSize,S,h]
  have H:=asepFiniteRangeMarkedRealTimeDecodedGridLaw D ρ hρ hρ1 p hp S hS
  let i:Fin (actualPalmMarkedTimeSize S+1):=⟨0,by omega⟩
  let j:Fin (actualPalmMarkedTimeSize S+1):=⟨1,by omega⟩
  have hij:=actualPalmMarkedRealTimeTwoStrictGrid s t (lt_of_le_of_ne hst h) S rfl hS hn
  let A:Set (Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)):={a|a j∈bulkMismatch D x V (a i)}
  have hm:MeasurableSet A:=by
    change MeasurableSet ((fun a:Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D)=>(a i,a j)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.2∈bulkMismatch D x V z.1})
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (bulkMismatch_pairMeasurable D x V)
  have hf:Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun k=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS k)):=measurable_pi_lambda _ fun k=>asepFiniteRangeMarkedPathStateMeasurable D _
  have H':=congrArg (fun μ:Measure (Fin (actualPalmMarkedTimeSize S+1)→(ASEPFiniteRangeMarkedState D))=>μ A) H
  change (Measure.map _ (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)) A=asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS A at H'
  rw [Measure.map_apply hf hm] at H'
  have Hmass:asepFiniteRangeMarkedTimeSetLaw D ρ hρ hρ1 p hp S hS A≤
      ENNReal.ofReal (((8*(∑k∈D,p k))*((actualPalmMarkedTimeGrid S hS j:ℝ)-(actualPalmMarkedTimeGrid S hS i:ℝ)))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
    unfold A i j asepFiniteRangeMarkedTimeSetLaw
    have aux (n:ℕ) (hn:n=1) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ)
        (hsm:(8*(∑i∈D,p i))*((τ ⟨1,by omega⟩:ℝ)-(τ ⟨0,by omega⟩:ℝ))≤1/2):
        asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ {a|a ⟨1,by omega⟩∈bulkMismatch D x V (a ⟨0,by omega⟩)}≤
           ENNReal.ofReal (((8*(∑k∈D,p k))*((τ ⟨1,by omega⟩:ℝ)-(τ ⟨0,by omega⟩:ℝ)))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
      subst n
      exact bulkMismatch_twoGridBound D ρ hρ hρ1 p hp τ hτ x V hsm
    apply aux _ hn _ _
    rwa [hij.1,hij.2]
  have HE:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun k=>asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS k)) ⁻¹' A=
      {a|asepFiniteRangeMarkedPathState D a t∈bulkMismatch D x V (asepFiniteRangeMarkedPathState D a s)}:=by
    ext a
    change asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS j)∈bulkMismatch D x V (asepFiniteRangeMarkedPathState D a (actualPalmMarkedTimeGrid S hS i))↔_
    rw [hij.1,hij.2];rfl
  rw [HE] at H'
  rw [H']
  exact Hmass.trans_eq (by rw [hij.1,hij.2])


#print axioms bulkMismatch_realTimeBound
end
end ASEP1D
