import ASEPFiniteRangeMarkedCoordinateChangeBound
import ASEPFiniteRangeMarkedTwoGridMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCoordinateChangeMeasurable (D:Finset Site) (x:Site):MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.1 x≠z.2.1 x}:=by
  let f:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→Bool×Bool:=fun z=>(z.1.1 x,z.2.1 x)
  have hf:Measurable f:=((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))
  exact hf (MeasurableSet.of_discrete (s:={c:Bool×Bool|c.1≠c.2}))

theorem asepFiniteRangeMarkedTwoGridCoordinateChangeBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (x:Site) (τ:Fin 2→NNReal) (hτ:Monotone τ):
    asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 1 τ hτ {a|(a 0).1 x≠(a 1).1 x}≤
       ENNReal.ofReal (32*(∑i∈D,p i)*((τ 1:ℝ)-(τ 0:ℝ))):=by
  let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  let d:ℝ:=(τ 1:ℝ)-(τ 0:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hτ (show (0:Fin 2)≤1 by decide))
  let K:Kernel (Fin 1→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp d hd).comap (fun a=>a 0) (measurable_pi_apply 0)
  have hm:MeasurableSet {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).1 x≠(a 1).1 x}:=by
    change MeasurableSet ((fun a:Fin 2→(ASEPFiniteRangeMarkedState D)=>(a 0,a 1)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.1 x≠z.2.1 x})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (asepFiniteRangeMarkedCoordinateChangeMeasurable D x)
  rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeMarkedAppendLaw,Measure.map_apply (asepFiniteRangeMarkedFinSnocMeasurable D 1) hm]
  change (μ.compProd K) ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' _)≤_
  rw [Measure.compProd_apply (hm.preimage (asepFiniteRangeMarkedFinSnocMeasurable D 1))]
  have he:∀a:Fin 1→(ASEPFiniteRangeMarkedState D),K a (Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).1 x≠(a 1).1 x}))≤ENNReal.ofReal (32*(∑i∈D,p i)*d):=by
    intro a
    have H:Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|(a 0).1 x≠(a 1).1 x})={z| z.1 x≠(a 0).1 x}:=by
      ext z
      change (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) a z 0).1 x≠(Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) a z 1).1 x ↔ z.1 x≠(a 0).1 x
      exact ne_comm
    rw [H]
    exact asepFiniteRangeMarkedTransitionCoordinateChangeBound D p hp d hd (a 0) x
  calc
    _≤∫⁻a,ENNReal.ofReal (32*(∑i∈D,p i)*d) ∂μ:=lintegral_mono he
    _=_:=by simp [d]

#print axioms asepFiniteRangeMarkedCoordinateChangeMeasurable
#print axioms asepFiniteRangeMarkedTwoGridCoordinateChangeBound
end
end ASEPTwoPin
