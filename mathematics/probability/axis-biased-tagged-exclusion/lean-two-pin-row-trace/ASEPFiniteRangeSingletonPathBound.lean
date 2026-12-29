import ASEPFiniteRangeStrongOperatorLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepSingletonNeighborBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (a:(actualPalmCylinderGraph ρ p).topologicalClosure) (x y:Site) (hxy:neighbor x y):
    ‖a.1.1 {x}-a.1.1 {y}‖≤‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2‖:=by
  have h:=lp.norm_apply_le_norm (by norm_num:(2:ℝ≥0∞)≠0)
    (actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2) (1,(x,y),{x})
  change ‖actualGlobalReferenceArrowCoeff a.1.1 (1,(x,y),{x})‖≤_ at h
  simpa [actualGlobalReferenceArrowCoeff,hxy,swapSet] using h

theorem asepLatticeTranslationPathBound (z:Site):
    ∃C:ℝ,0≤C∧∀(f:Site→ℂ) (K:ℝ),0≤K→
      (∀x y,neighbor x y→‖f x-f y‖≤K)→∀x,‖f x-f (x+z)‖≤C*K:=by
  let Good:Site→Prop:=fun z=>∃C:ℝ,0≤C∧∀(f:Site→ℂ) (K:ℝ),0≤K→
      (∀x y,neighbor x y→‖f x-f y‖≤K)→∀x,‖f x-f (x+z)‖≤C*K
  have hz:Good 0:=⟨0,le_rfl,fun f K hK h x=>by simp⟩
  have hadd(x y:Site)(hx:Good x)(hy:Good y):Good (x+y):=by
    obtain ⟨C,hC,H⟩:=hx
    obtain ⟨D,hD,J⟩:=hy
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro f K hK h a
    calc
      _=‖(f a-f (a+x))+(f (a+x)-f ((a+x)+y))‖:=by rw [add_assoc];congr 1;ring
      _≤‖f a-f (a+x)‖+‖f (a+x)-f ((a+x)+y)‖:=norm_add_le _ _
      _≤C*K+D*K:=add_le_add (H f K hK h a) (J f K hK h (a+x))
      _=_:=by ring
  have hu:∀i:Fin 4,Good (asepFiniteRangeDirection i):=by
    intro i
    refine ⟨1,zero_le_one,?_⟩
    intro f K hK h x
    rw [one_mul]
    apply h
    exact actualPalmNearestDirectionNeighbor x i
  have hX:∀i:ℤ,Good (i,0):=by
    intro i;induction i using Int.induction_on with
    | zero=>exact hz
    | succ n ih=>
      have H:=hadd ((n:ℤ),0) (asepFiniteRangeDirection 0) ih (hu 0)
      simpa [asepFiniteRangeDirection,actualNearestTagKind,actualPalmDirection] using H
    | pred n ih=>
      have H:=hadd (-(n:ℤ),0) (asepFiniteRangeDirection 1) ih (hu 1)
      simpa [asepFiniteRangeDirection,actualNearestTagKind,actualPalmDirection,sub_eq_add_neg] using H
  have hY:∀i:ℤ,Good (0,i):=by
    intro i;induction i using Int.induction_on with
    | zero=>exact hz
    | succ n ih=>
      have H:=hadd (0,(n:ℤ)) (asepFiniteRangeDirection 2) ih (hu 2)
      simpa [asepFiniteRangeDirection,actualNearestTagKind,actualPalmDirection] using H
    | pred n ih=>
      have H:=hadd (0,-(n:ℤ)) (asepFiniteRangeDirection 3) ih (hu 3)
      simpa [asepFiniteRangeDirection,actualNearestTagKind,actualPalmDirection,sub_eq_add_neg] using H
  obtain ⟨a,b⟩:=z
  change Good (a,b)
  simpa using hadd (a,0) (0,b) (hX a) (hY b)
#print axioms asepSingletonNeighborBound
#print axioms asepLatticeTranslationPathBound
end
end ASEPTwoPin
