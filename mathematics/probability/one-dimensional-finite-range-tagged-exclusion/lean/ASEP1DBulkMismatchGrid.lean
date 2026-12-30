import ASEP1DBulkMismatchMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkMismatch_twoGridBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→NNReal) (hτ:Monotone τ)
    (x:Site) (V:Finset Site) (hsmall:(8*(∑i∈D,p i))*((τ 1:ℝ)-(τ 0:ℝ))≤1/2):
    asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 1 τ hτ {a|a 1∈bulkMismatch D x V (a 0)}≤
       ENNReal.ofReal (((8*(∑i∈D,p i))*((τ 1:ℝ)-(τ 0:ℝ)))^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
  let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  let d:ℝ:=(τ 1:ℝ)-(τ 0:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hτ (show (0:Fin 2)≤1 by decide))
  let K:Kernel (Fin 1→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp d hd).comap (fun a=>a 0) (measurable_pi_apply 0)
  have hm:MeasurableSet {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈bulkMismatch D x V (a 0)}:=by
    change MeasurableSet ((fun a:Fin 2→(ASEPFiniteRangeMarkedState D)=>(a 0,a 1)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.2∈bulkMismatch D x V z.1})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (bulkMismatch_pairMeasurable D x V)
  rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeMarkedAppendLaw,Measure.map_apply (asepFiniteRangeMarkedFinSnocMeasurable D 1) hm]
  change (μ.compProd K) ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' _)≤_
  rw [Measure.compProd_apply (hm.preimage (asepFiniteRangeMarkedFinSnocMeasurable D 1))]
  have he:∀a:Fin 1→(ASEPFiniteRangeMarkedState D),K a (Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈bulkMismatch D x V (a 0)}))≤ENNReal.ofReal (((8*(∑i∈D,p i))*d)^2*actualPalmMarkedTaylorTailConstant (insert x V).card):=by
    intro a
    have H:Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈bulkMismatch D x V (a 0)})=bulkMismatch D x V (a 0):=by
      ext z
      rfl
    rw [H]
    exact bulkMismatch_transition_bound D p hp x V (a 0) d hd hsmall
  calc
    _≤∫⁻a,ENNReal.ofReal (((8*(∑i∈D,p i))*d)^2*actualPalmMarkedTaylorTailConstant (insert x V).card) ∂μ:=lintegral_mono he
    _=_:=by simp [d]


#print axioms bulkMismatch_twoGridBound
end
end ASEP1D
