import ASEPActualPalmMarkedJumpMismatchTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedJumpMismatchMeasurable (i:Fin 4) (x:Site):MeasurableSet
    {z:ActualPalmMarkedState×ActualPalmMarkedState|z.2∈actualPalmMarkedJumpMismatchEvent i x z.1}:=by
  let f:ActualPalmMarkedState×ActualPalmMarkedState→ℕ×ℕ:=fun z=>(z.1.2 i,z.2.2 i)
  have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hcount:MeasurableSet {z:ActualPalmMarkedState×ActualPalmMarkedState|z.1.2 i<z.2.2 i}:=hf (MeasurableSet.of_discrete (s:={c:ℕ×ℕ|c.1<c.2}))
  have hgate:MeasurableSet {z:ActualPalmMarkedState×ActualPalmMarkedState|actualPalmArrowGate (i,none) z.1.1≠true}:=by
    have H:ActualPalmMarkedCylinderSet {u:ActualPalmMarkedState|actualPalmArrowGate (i,none) u.1≠true}:=by
      refine ⟨actualPalmArrowGateSupport (i,none),fun η ξ c h=>?_⟩
      change actualPalmArrowGate (i,none) η≠true↔actualPalmArrowGate (i,none) ξ≠true
      rw [actualPalmArrowGateSupportCongr (i,none) η ξ h]
    exact (actualPalmMarkedCylinderSetMeasurable _ H).preimage measurable_fst
  let g:ActualPalmMarkedState×ActualPalmMarkedState→Bool×Bool:=fun z=>(z.2.1 x,z.1.1 (actualPalmArrowPermutation (i,none) x))
  have hg:Measurable g:=((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  have hneq:MeasurableSet {z:ActualPalmMarkedState×ActualPalmMarkedState|z.2.1 x≠z.1.1 (actualPalmArrowPermutation (i,none) x)}:=hg (MeasurableSet.of_discrete (s:={b:Bool×Bool|b.1≠b.2}))
  exact hcount.inter (hgate.union hneq)

theorem actualPalmMarkedTwoGridJumpMismatchBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→NNReal) (hτ:Monotone τ)
    (i:Fin 4) (x:Site) (hsmall:(16*(∑i:Fin 4,p i))*((τ 1:ℝ)-(τ 0:ℝ))≤1/2):
    actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp 1 τ hτ {a|a 1∈actualPalmMarkedJumpMismatchEvent i x (a 0)}≤
       ENNReal.ofReal (2*((16*(∑i:Fin 4,p i))*((τ 1:ℝ)-(τ 0:ℝ)))^2):=by
  let μ:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  haveI:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  let d:ℝ:=(τ 1:ℝ)-(τ 0:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hτ (show (0:Fin 2)≤1 by decide))
  let K:Kernel (Fin 1→ActualPalmMarkedState) ActualPalmMarkedState:=(actualPalmMarkedMarkovKernel p hp d hd).comap (fun a=>a 0) (measurable_pi_apply 0)
  have hm:MeasurableSet {a:Fin 2→ActualPalmMarkedState|a 1∈actualPalmMarkedJumpMismatchEvent i x (a 0)}:=by
    change MeasurableSet ((fun a:Fin 2→ActualPalmMarkedState=>(a 0,a 1)) ⁻¹' {z:ActualPalmMarkedState×ActualPalmMarkedState|z.2∈actualPalmMarkedJumpMismatchEvent i x z.1})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (actualPalmMarkedJumpMismatchMeasurable i x)
  rw [actualPalmMarkedFiniteGridLaw,actualPalmMarkedAppendLaw,Measure.map_apply (actualPalmMarkedFinSnocMeasurable 1) hm]
  change (μ.compProd K) ((fun q:(Fin 1→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2) ⁻¹' _)≤_
  rw [Measure.compProd_apply (hm.preimage (actualPalmMarkedFinSnocMeasurable 1))]
  have he:∀a:Fin 1→ActualPalmMarkedState,K a (Prod.mk a ⁻¹' ((fun q:(Fin 1→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2) ⁻¹' {a:Fin 2→ActualPalmMarkedState|a 1∈actualPalmMarkedJumpMismatchEvent i x (a 0)}))≤ENNReal.ofReal (2*((16*(∑i:Fin 4,p i))*d)^2):=by
    intro a
    have H:Prod.mk a ⁻¹' ((fun q:(Fin 1→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2) ⁻¹' {a:Fin 2→ActualPalmMarkedState|a 1∈actualPalmMarkedJumpMismatchEvent i x (a 0)})=actualPalmMarkedJumpMismatchEvent i x (a 0):=by
      ext z
      rfl
    rw [H]
    exact actualPalmMarkedTransitionJumpMismatchBound p hp d hd hsmall i x (a 0)
  calc
    _≤∫⁻a,ENNReal.ofReal (2*((16*(∑i:Fin 4,p i))*d)^2) ∂μ:=lintegral_mono he
    _=_:=by simp [d]

#print axioms actualPalmMarkedJumpMismatchMeasurable
#print axioms actualPalmMarkedTwoGridJumpMismatchBound
end
end ASEPTwoPin
