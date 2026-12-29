import ASEPFiniteRangeMarkedCountJumpBound
import ASEPFiniteRangeMarkedTwoGridMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCountChangeMeasurable (D:Finset Site):MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2≠z.2.2}:=by
  let f:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→(ASEPFiniteRangeCountRegister D)×(ASEPFiniteRangeCountRegister D):=fun z=>(z.1.2,z.2.2)
  have hf:Measurable f:=(measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  exact hf (MeasurableSet.of_discrete (s:={c:(ASEPFiniteRangeCountRegister D)×(ASEPFiniteRangeCountRegister D)|c.1≠c.2}))

theorem asepFiniteRangeMarkedTwoGridCountChangeBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→NNReal) (hτ:Monotone τ):
    asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 1 τ hτ {a|(a 0).2≠(a 1).2}≤
       ENNReal.ofReal ((∑i∈D,p i)*((τ 1:ℝ)-(τ 0:ℝ))):=by
  let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  let d:ℝ:=(τ 1:ℝ)-(τ 0:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hτ (show (0:Fin 2)≤1 by decide))
  let K:Kernel (Fin 1→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp d hd).comap (fun a=>a 0) (measurable_pi_apply 0)
  have hm:MeasurableSet {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).2≠(a 1).2}:=by
    change MeasurableSet ((fun a:Fin 2→(ASEPFiniteRangeMarkedState D)=>(a 0,a 1)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2≠z.2.2})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (asepFiniteRangeMarkedCountChangeMeasurable D)
  rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeMarkedAppendLaw,Measure.map_apply (asepFiniteRangeMarkedFinSnocMeasurable D 1) hm]
  change (μ.compProd K) ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' _)≤_
  rw [Measure.compProd_apply (hm.preimage (asepFiniteRangeMarkedFinSnocMeasurable D 1))]
  have he:∀a:Fin 1→(ASEPFiniteRangeMarkedState D),K a (Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).2≠(a 1).2}))≤ENNReal.ofReal ((∑i∈D,p i)*d):=by
    intro a
    have H:Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).2≠(a 1).2})={z| z.2≠(a 0).2}:=by
      ext z
      change (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) a z 0).2≠(Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) a z 1).2 ↔ z.2≠(a 0).2
      exact ne_comm
    rw [H]
    exact asepFiniteRangeMarkedTransitionCountChangeBound D p hp d hd (a 0)
  calc
    _≤∫⁻a,ENNReal.ofReal ((∑i∈D,p i)*d) ∂μ:=lintegral_mono he
    _=_:=by simp [d]

#print axioms asepFiniteRangeMarkedCountChangeMeasurable
#print axioms asepFiniteRangeMarkedTwoGridCountChangeBound
end
end ASEPTwoPin
