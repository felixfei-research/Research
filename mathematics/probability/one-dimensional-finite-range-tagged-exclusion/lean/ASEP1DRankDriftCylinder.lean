import ASEP1DActualRankMeshL1
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankDriftBound (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  ∑z∈S,p z*(tagBetween z).card + ∑z∈S,p z*(rankBulkSites z).card
theorem rankDrift_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (η:ℤ→Bool):
    |rankDrift S p η|≤rankDriftBound S p:=by
  unfold rankDrift rankTagDrift rankBulkDrift rankDriftBound
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro z _
    rw [abs_mul,abs_of_nonneg (hp z)]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    split_ifs
    · exact relTagRank_bound η z
    · simp
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro z _
    rw [abs_mul,abs_of_nonneg (hp z)]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑a∈rankBulkSites z,(1:ℝ):=Finset.sum_le_sum fun a _=>by split_ifs;exact relBulkRank_bound a z;norm_num
      _=_:=by simp
def rankDriftSupport (S:Finset ℤ):Finset Site:=
  S.biUnion fun z=>insert (lineSite (squeeze z))
    (((tagBetween z).image fun a=>lineSite (squeeze a))∪
      (rankBulkSites z).biUnion fun a=>{lineSite (squeeze a),lineSite (squeeze (a+z))})
theorem rankDrift_support (S:Finset ℤ) (p:ℤ→ℝ) (η ξ:Site→Bool)
    (h:∀x∈rankDriftSupport S,η x=ξ x):
    rankDrift S p (lineConfig η)=rankDrift S p (lineConfig ξ):=by
  unfold rankDrift rankTagDrift rankBulkDrift
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro z hz
    have hx:lineSite (squeeze z)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_self _ _⟩
    have he:strictBetweenCount (palmOccupation (lineConfig η)) 0 z=
        strictBetweenCount (palmOccupation (lineConfig ξ)) 0 z:=by
      unfold strictBetweenCount
      apply Finset.sum_congr rfl
      intro a ha
      have hh:lineSite (squeeze a)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩))⟩
      unfold occupationInt palmOccupation lineConfig
      rw [h _ hh]
    unfold lineConfig relTagRankIncrement at *
    have hx':η (lineSite (squeeze z))=ξ (lineSite (squeeze z)):=h _ hx
    rw [he,hx']
  · apply Finset.sum_congr rfl
    intro z hz
    congr 1
    apply Finset.sum_congr rfl;intro a ha
    have h1:lineSite (squeeze a)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩))⟩
    have h2:lineSite (squeeze (a+z))∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩))⟩
    unfold bulkGate lineConfig
    rw [h _ h1,h _ h2]
def rankDriftObservable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(rankDrift S p (lineConfig v.1):ℂ)) (rankDriftBound S p)
    (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using rankDrift_bound S p hp (lineConfig v.1)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankDriftSupport S,
      fun η ξ c h=>congrArg Complex.ofReal (rankDrift_support S p η ξ h)⟩⟩
theorem rankDriftObservable_apply (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (rankDriftObservable S p hp).1 u=(rankDrift S p (lineConfig u.1):ℂ):=rfl
theorem rankDriftBound_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):0≤rankDriftBound S p:=
  (abs_nonneg _).trans (rankDrift_bound S p hp (fun _=>false))
theorem rankDriftObservable_norm (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ‖rankDriftObservable S p hp‖≤rankDriftBound S p:=by
  apply lp.norm_le_of_forall_le (rankDriftBound_nonneg S p hp)
  intro v;change ‖(rankDriftObservable S p hp).1 v‖≤_
  rw [rankDriftObservable_apply]
  simpa [Complex.norm_real,Real.norm_eq_abs] using rankDrift_bound S p hp (lineConfig v.1)
#print axioms rankDrift_bound
#print axioms rankDrift_support
#print axioms rankDriftObservable_apply
#print axioms rankDriftBound_nonneg
#print axioms rankDriftObservable_norm
end
end ASEP1D
