import ASEPFiniteRangeBulkTranslatedSwapGood
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeBulkSwapDirectionComparison (A:Set Site) (z:Site)
    (h:asepFiniteRangeCayleyReach A 0 z)
    (hpun:∀x:Site,x≠0→x+z≠0→asepFiniteRangePuncturedReach A x (x+z)):
    ∃C:ℝ,0≤C∧∀f,asepFiniteRangeBulkSwapDirectionMass f z≤
      ENNReal.ofReal C*asepFiniteRangeBulkSwapSupportMass A f:=by
  obtain ⟨B,C,hC,H⟩:=asepFiniteRangeBulkTranslatedSwapGood A z h
  have hb(x:Site):∃K:ℝ,0≤K∧∀f,asepFiniteRangeBulkSwapMassTerm f z x≤
      ENNReal.ofReal K*asepFiniteRangeBulkSwapSupportMass A f:=by
    by_cases hx:x≠0∧x+z≠0
    · obtain ⟨K,hK,H0⟩:=asepFiniteRangePuncturedSwapLeSupport A (hpun x hx.1 hx.2)
      exact ⟨K,hK,fun f=>by simp [asepFiniteRangeBulkSwapMassTerm,hx,H0 f]⟩
    · exact ⟨0,le_rfl,fun f=>by simp [asepFiniteRangeBulkSwapMassTerm,hx]⟩
  choose K hK HK using hb
  refine ⟨C+∑x∈B,K x,add_nonneg hC (Finset.sum_nonneg fun x _=>hK x),fun f=>?_⟩
  have hE:asepFiniteRangeBulkSwapDirectionMass f z=
      (∑'x:Site,if x∉B then asepFiniteRangeBulkSwapMassTerm f z x else 0)+
      ∑x∈B,asepFiniteRangeBulkSwapMassTerm f z x:=by
    unfold asepFiniteRangeBulkSwapDirectionMass
    have hsplit(x:Site):asepFiniteRangeBulkSwapMassTerm f z x=
       (if x∉B then asepFiniteRangeBulkSwapMassTerm f z x else 0)+
       (if x∈B then asepFiniteRangeBulkSwapMassTerm f z x else 0):=by
      by_cases hx:x∈B <;> simp [hx]
    rw [tsum_congr hsplit]
    rw [ENNReal.tsum_add,tsum_eq_sum (s:=B) (f:=fun x=>if x∈B then asepFiniteRangeBulkSwapMassTerm f z x else 0) (by intro x hx;simp [hx])]
    congr 1
    exact Finset.sum_congr rfl fun x hx=>if_pos hx
  rw [hE,ENNReal.ofReal_add hC (Finset.sum_nonneg fun x _=>hK x),add_mul,ENNReal.ofReal_sum_of_nonneg (fun x _=>hK x),Finset.sum_mul]
  exact add_le_add (H f) (Finset.sum_le_sum fun x _=>HK x f)

theorem asepFiniteRangeGeneratingBulkSwapDirectionComparison (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤) (z:Site):
    ∃C:ℝ,0≤C∧∀f,asepFiniteRangeBulkSwapDirectionMass f z≤
      ENNReal.ofReal C*asepFiniteRangeBulkSwapSupportMass (asepFiniteRangeSymPositiveSupport S p) f:=by
  let A:=asepFiniteRangeSymPositiveSupport S p
  have hA:∀z:Site,-z∈A↔z∈A:=by intro z; simp [A,asepFiniteRangeSymPositiveSupport,or_comm]
  have hgen':AddSubgroup.closure A=⊤:=by
    apply top_unique
    rw [←hgen]
    exact AddSubgroup.closure_mono (fun z hz=>Or.inl hz)
  exact asepFiniteRangeBulkSwapDirectionComparison A z (asepFiniteRangeCayleyConnected A hA hgen' 0 z)
    (fun x hx hy=>asepFiniteRangeGeneratingPuncturedSupport S hS p hp hpos hgen x (x+z) hx hy)

#print axioms asepFiniteRangeBulkSwapDirectionComparison
#print axioms asepFiniteRangeGeneratingBulkSwapDirectionComparison
end
end ASEPTwoPin
