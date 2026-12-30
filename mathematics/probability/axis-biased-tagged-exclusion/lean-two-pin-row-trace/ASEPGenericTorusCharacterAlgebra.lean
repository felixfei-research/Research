import ASEPGenericTorusCharacter
open Classical Finset BigOperators Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepTorusCharacterSpan (I:Type*) [Fintype I]:Submodule ℂ C(I→Circle,ℂ):=
  Submodule.span ℂ (Set.range (asepTorusCharacter (I:=I)))
theorem asepTorusCharacterMem {I:Type*} [Fintype I] (k:I→ℤ):asepTorusCharacter k∈asepTorusCharacterSpan I:=
  Submodule.subset_span ⟨k,rfl⟩
theorem asepTorusCharacterSpanMul {I:Type*} [Fintype I] (f g:C(I→Circle,ℂ)) (hf:f∈asepTorusCharacterSpan I) (hg:g∈asepTorusCharacterSpan I):f*g∈asepTorusCharacterSpan I:=by
  have H(k:I→ℤ)(g:C(I→Circle,ℂ))(hg:g∈asepTorusCharacterSpan I):asepTorusCharacter k*g∈asepTorusCharacterSpan I:=by
    induction hg using Submodule.span_induction with
    | mem g hg=>
      obtain ⟨l,rfl⟩:=hg
      rw [←asepTorusCharacterAdd]
      exact asepTorusCharacterMem _
    | zero=>simpa using (asepTorusCharacterSpan I).zero_mem
    | add x y hx hy ihx ihy=>rw [mul_add];exact (asepTorusCharacterSpan I).add_mem ihx ihy
    | smul c x hx ih=>rw [mul_smul_comm];exact (asepTorusCharacterSpan I).smul_mem _ ih
  induction hf using Submodule.span_induction with
  | mem f hf=>obtain ⟨k,rfl⟩:=hf;exact H k g hg
  | zero=>simpa using (asepTorusCharacterSpan I).zero_mem
  | add x y hx hy ihx ihy=>rw [add_mul];exact (asepTorusCharacterSpan I).add_mem ihx ihy
  | smul c x hx ih=>rw [smul_mul_assoc];exact (asepTorusCharacterSpan I).smul_mem _ ih
theorem asepTorusCharacterSpanStar {I:Type*} [Fintype I] (f:C(I→Circle,ℂ)) (hf:f∈asepTorusCharacterSpan I):star f∈asepTorusCharacterSpan I:=by
  induction hf using Submodule.span_induction with
  | mem f hf=>obtain ⟨k,rfl⟩:=hf;rw [asepTorusCharacterStar];exact asepTorusCharacterMem _
  | zero=>simpa using (asepTorusCharacterSpan I).zero_mem
  | add x y hx hy ihx ihy=>rw [star_add];exact (asepTorusCharacterSpan I).add_mem ihx ihy
  | smul c x hx ih=>rw [star_smul];exact (asepTorusCharacterSpan I).smul_mem _ ih
def asepTorusCharacterAlgebra (I:Type*) [Fintype I]:StarSubalgebra ℂ C(I→Circle,ℂ) where
  carrier:=asepTorusCharacterSpan I
  mul_mem':=asepTorusCharacterSpanMul _ _
  add_mem':=(asepTorusCharacterSpan I).add_mem
  algebraMap_mem':=by
    intro c
    have h1:1∈asepTorusCharacterSpan I:=by rw [←asepTorusCharacterZero (I:=I)];exact asepTorusCharacterMem _
    simpa only [Algebra.smul_def,mul_one] using (asepTorusCharacterSpan I).smul_mem c h1
  star_mem':=asepTorusCharacterSpanStar _
theorem asepTorusCharacterAlgebraDense (I:Type*) [Fintype I]:
    (asepTorusCharacterAlgebra I).topologicalClosure=⊤:=by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  have H:∃i,x i≠y i:=by
    by_contra! hc
    exact hxy (funext hc)
  obtain ⟨i,hi⟩:=H
  refine ⟨asepTorusCharacter (fun j=>if j=i then 1 else 0),⟨_,asepTorusCharacterMem _,rfl⟩,?_⟩
  rw [asepTorusCharacterCoord,asepTorusCharacterCoord]
  exact fun h=>hi (Circle.ext h)
theorem asepTorusCharacterApprox (I:Type*) [Fintype I] (f:C(I→Circle,ℂ)) (ε:ℝ) (hε:0<ε):
    ∃g:C(I→Circle,ℂ),g∈asepTorusCharacterSpan I∧‖f-g‖<ε:=by
  have hf:f∈closure (asepTorusCharacterAlgebra I: Set C(I→Circle,ℂ)):=by
    change f∈(asepTorusCharacterAlgebra I).topologicalClosure
    rw [asepTorusCharacterAlgebraDense]
    exact StarSubalgebra.mem_top
  obtain ⟨g,hg,hg'⟩:=Metric.mem_closure_iff.mp hf ε hε
  exact ⟨g,hg,by simpa [dist_eq_norm] using hg'⟩
#print axioms asepTorusCharacterMem
#print axioms asepTorusCharacterSpanMul
#print axioms asepTorusCharacterSpanStar
#print axioms asepTorusCharacterAlgebraDense
#print axioms asepTorusCharacterApprox
end
end ASEPTwoPin
