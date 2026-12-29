import ASEPFiniteRangeDegreeGraph
import ASEPActualPalmFullDegreeDomain
open Filter Topology Set Finset BigOperators
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeDegreeGraphFirstRangeClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ):
    IsClosed (↑(Submodule.map (ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).toLinearMap
      (asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure):Set GlobalCloudL2):=by
  let G:=(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure
  haveI:IsClosed (G:Set (GlobalCloudL2×GlobalCloudL2)):=Submodule.isClosed_topologicalClosure _
  haveI:CompleteSpace G:=IsClosed.completeSpace_coe
  let C:=26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|)
  let T:=fun z:G=>z.1.1
  have hT:AntilipschitzWith (⟨max 1 C,le_trans zero_le_one (le_max_left _ _)⟩:NNReal) T:=by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    change dist a.1 b.1≤_ * dist a.1.1 b.1.1
    rw [dist_eq_norm,dist_eq_norm,Prod.norm_def,max_le_iff]
    have h:=asepFiniteRangeDegreeGraphNormBound ρ hρ hρ1 S hS p hp hpos m (a.1-b.1) (G.sub_mem a.2 b.2)
    change ‖a.1.2-b.1.2‖≤C*‖a.1.1-b.1.1‖ at h
    constructor
    · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hh:IsClosed (Set.range T):=hT.isClosed_range (uniformContinuous_fst.comp uniformContinuous_subtype_val)
  convert hh using 1
  ext f
  constructor
  · intro hf
    obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hf
    exact ⟨⟨a,ha⟩,he⟩
  · rintro ⟨a,ha⟩
    exact Submodule.mem_map.mpr ⟨a.1,a.2,ha⟩

theorem asepFiniteRangeDegreeGraphFirstRangeContains (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈S,p i) (m:ℕ) (f:GlobalCloudL2)
    (hf:actualDegreeAtMost m f):
    ∃a∈(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure,a.1=f:=by
  let G:=(asepFiniteRangeDegreeGraph ρ S p m).topologicalClosure
  let R:=Submodule.map (ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2).toLinearMap G
  haveI:IsClosed (R:Set GlobalCloudL2):=asepFiniteRangeDegreeGraphFirstRangeClosed ρ hρ hρ1 S hS p hp hpos m
  haveI:CompleteSpace R:=IsClosed.completeSpace_coe
  have hmem:f∈R:=by
    rw [←Submodule.orthogonal_orthogonal R,Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hlow:∀B:Finset Site,B.card≤m→v B=0:=by
      intro B hB
      let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
      have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;exact hA (Finset.Subset.refl B))]
      have hm:actualDegreeAtMost m g:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;omega)]
      let a:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp B g hG,asepFiniteRangeCylinderGeneratorLp ρ S p B g hG)
      have ha:a∈asepFiniteRangeDegreeGraph ρ S p m:=⟨Submodule.subset_span ⟨B,g,hG,rfl⟩,hm⟩
      have hR:a.1∈R:=Submodule.mem_map.mpr ⟨a,(asepFiniteRangeDegreeGraph ρ S p m).le_topologicalClosure ha,rfl⟩
      have H:=hv a.1 hR
      rw [lp.inner_eq_tsum] at H
      have he:∀A,inner ℂ (a.1 A) (v A)=if A=B then v B else 0:=by
        intro A
        change inner ℂ (g A) (v A)=_
        unfold g
        split_ifs with hAB
        · subst A;simp [RCLike.inner_apply]
        · simp
      simp_rw [he,tsum_ite_eq] at H
      exact H
    rw [lp.inner_eq_tsum]
    rw [show (fun B:Finset Site=>inner ℂ (v B) (f B))=(fun _=>0) from funext (fun B=>by
      
      by_cases hB:B.card≤m
      · rw [hlow B hB]; simp
      · rw [hf B (by omega)]; simp) ]
    simp
  obtain ⟨a,ha,he⟩:=Submodule.mem_map.mp hmem
  exact ⟨a,ha,he⟩

#print axioms asepFiniteRangeDegreeGraphFirstRangeClosed
#print axioms asepFiniteRangeDegreeGraphFirstRangeContains
end
end ASEPTwoPin
