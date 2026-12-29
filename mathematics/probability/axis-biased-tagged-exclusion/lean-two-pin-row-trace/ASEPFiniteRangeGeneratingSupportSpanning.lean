import ASEPFiniteRangeCarrierGeneratorExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeGeneratingSupportSpanning (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    ∃i j:{z:Site // z∈S},0<p i.val∧0<p j.val∧i.val.1*j.val.2-i.val.2*j.val.1≠0:=by
  obtain ⟨z,hz,hp0⟩:=Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hzpos:0<p z:=lt_of_le_of_ne (hp z) (Ne.symm hp0)
  let i:{z:Site // z∈S}:=⟨z,hz⟩
  by_contra! H
  let f:Site→+ℤ:=
    {toFun:=fun w=>z.1*w.2-z.2*w.1
     map_zero':=by simp
     map_add':=by
      intro x y
      change z.1*(x.2+y.2)-z.2*(x.1+y.1)=z.1*x.2-z.2*x.1+(z.1*y.2-z.2*y.1)
      ring}
  have hsub:({w:Site|w∈S∧0<p w}:Set Site)⊆f.ker:=by
    intro w hw
    exact H i ⟨w,hw.1⟩ hzpos hw.2
  have hker: (⊤:AddSubgroup Site)≤f.ker:=by
    rw [←hgen]
    exact (AddSubgroup.closure_le f.ker).mpr hsub
  have H1:f ((1,0):Site)=0:=hker (AddSubgroup.mem_top _)
  have H2:f ((0,1):Site)=0:=hker (AddSubgroup.mem_top _)
  have hz1:z.1=0:=by simpa [f] using H2
  have hz2:z.2=0:=by simpa [f] using H1
  apply hS z hz
  exact Prod.ext hz1 hz2

#print axioms asepFiniteRangeGeneratingSupportSpanning
end
end ASEPTwoPin
