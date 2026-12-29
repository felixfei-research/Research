import ASEPFiniteRangeMarkedJumpMismatchTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedJumpMismatchMeasurable (D:Finset Site) (i:{z:Site // z∈D}) (x:Site):MeasurableSet
    {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.2∈asepFiniteRangeMarkedJumpMismatchEvent D i x z.1}:=by
  let f:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→ℕ×ℕ:=fun z=>(z.1.2 i,z.2.2 i)
  have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hcount:MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.1.2 i<z.2.2 i}:=hf (MeasurableSet.of_discrete (s:={c:ℕ×ℕ|c.1<c.2}))
  have hgate:MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|asepFiniteRangeArrowGate (i.val,none) z.1.1≠true}:=by
    have H:ASEPFiniteRangeMarkedCylinderSet D {u:(ASEPFiniteRangeMarkedState D)|asepFiniteRangeArrowGate (i.val,none) u.1≠true}:=by
      refine ⟨asepFiniteRangeArrowGateSupport (i.val,none),fun η ξ c h=>?_⟩
      change asepFiniteRangeArrowGate (i.val,none) η≠true↔asepFiniteRangeArrowGate (i.val,none) ξ≠true
      rw [asepFiniteRangeArrowGateSupportCongr (i.val,none) η ξ h]
    exact (asepFiniteRangeMarkedCylinderSetMeasurable D _ H).preimage measurable_fst
  let g:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→Bool×Bool:=fun z=>(z.2.1 x,z.1.1 (asepFiniteRangeArrowPermutation (i.val,none) x))
  have hg:Measurable g:=((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)).prodMk ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  have hneq:MeasurableSet {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.2.1 x≠z.1.1 (asepFiniteRangeArrowPermutation (i.val,none) x)}:=hg (MeasurableSet.of_discrete (s:={b:Bool×Bool|b.1≠b.2}))
  exact hcount.inter (hgate.union hneq)

theorem asepFiniteRangeMarkedTwoGridJumpMismatchBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (τ:Fin 2→NNReal) (hτ:Monotone τ)
    (i:{z:Site // z∈D}) (x:Site) (hsmall:(16*(∑i∈D,p i))*((τ 1:ℝ)-(τ 0:ℝ))≤1/2):
    asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 1 τ hτ {a|a 1∈asepFiniteRangeMarkedJumpMismatchEvent D i x (a 0)}≤
       ENNReal.ofReal (2*((16*(∑i∈D,p i))*((τ 1:ℝ)-(τ 0:ℝ)))^2):=by
  let μ:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp 0 (Fin.init τ) (fun i j h=>hτ h)
  let d:ℝ:=(τ 1:ℝ)-(τ 0:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hτ (show (0:Fin 2)≤1 by decide))
  let K:Kernel (Fin 1→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp d hd).comap (fun a=>a 0) (measurable_pi_apply 0)
  have hm:MeasurableSet {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈asepFiniteRangeMarkedJumpMismatchEvent D i x (a 0)}:=by
    change MeasurableSet ((fun a:Fin 2→(ASEPFiniteRangeMarkedState D)=>(a 0,a 1)) ⁻¹' {z:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)|z.2∈asepFiniteRangeMarkedJumpMismatchEvent D i x z.1})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (asepFiniteRangeMarkedJumpMismatchMeasurable D i x)
  rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeMarkedAppendLaw,Measure.map_apply (asepFiniteRangeMarkedFinSnocMeasurable D 1) hm]
  change (μ.compProd K) ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' _)≤_
  rw [Measure.compProd_apply (hm.preimage (asepFiniteRangeMarkedFinSnocMeasurable D 1))]
  have he:∀a:Fin 1→(ASEPFiniteRangeMarkedState D),K a (Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈asepFiniteRangeMarkedJumpMismatchEvent D i x (a 0)}))≤ENNReal.ofReal (2*((16*(∑i∈D,p i))*d)^2):=by
    intro a
    have H:Prod.mk a ⁻¹' ((fun q:(Fin 1→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2) ⁻¹' {a:Fin 2→(ASEPFiniteRangeMarkedState D)|a 1∈asepFiniteRangeMarkedJumpMismatchEvent D i x (a 0)})=asepFiniteRangeMarkedJumpMismatchEvent D i x (a 0):=by
      ext z
      rfl
    rw [H]
    exact asepFiniteRangeMarkedTransitionJumpMismatchBound D p hp d hd hsmall i x (a 0)
  calc
    _≤∫⁻a,ENNReal.ofReal (2*((16*(∑i∈D,p i))*d)^2) ∂μ:=lintegral_mono he
    _=_:=by simp [d]

#print axioms asepFiniteRangeMarkedJumpMismatchMeasurable
#print axioms asepFiniteRangeMarkedTwoGridJumpMismatchBound
end
end ASEPTwoPin
