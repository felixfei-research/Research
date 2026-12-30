import ASEP1DActualRankJumpSquareL1
import ASEP1DRankStepSquareHistory
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000

def rankSquareCoefficientBound (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  ∑z∈S,p z*(((tagBetween z).card:ℝ)^2+(bulkCrossSet z).card)
theorem rankSquareCoefficient_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (η:ℤ→Bool):
    |rankSquareCoefficient S p η|≤rankSquareCoefficientBound S p:=by
  unfold rankSquareCoefficient rankSquareCoefficientBound
  rw [abs_of_nonneg (Finset.sum_nonneg fun z _=>mul_nonneg (hp z) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _=>by split_ifs <;> positivity)))]
  apply Finset.sum_le_sum;intro z _
  apply mul_le_mul_of_nonneg_left _ (hp z)
  apply add_le_add
  · unfold tagDirectionDrift
    split_ifs
    · have h:=relTagRank_bound η z
      exact sq_le_sq' ((neg_le_neg h).trans (neg_abs_le _)) ((le_abs_self _).trans h)
    · simp
  · calc
      _≤∑a∈bulkCrossSet z,(1:ℝ):=Finset.sum_le_sum fun a _=>by
        split_ifs
        · have h:=relBulkRank_bound a z
          have H:=sq_le_sq' ((neg_le_neg h).trans (neg_abs_le _)) ((le_abs_self _).trans h)
          calc
            _≤(1:ℝ)^2:=H
            _=1:=by norm_num
        · norm_num
      _=_:=by simp
theorem rankSquareCoefficient_support (S:Finset ℤ) (p:ℤ→ℝ) (η ξ:Site→Bool)
    (h:∀x∈rankDriftSupport S,η x=ξ x):
    rankSquareCoefficient S p (lineConfig η)=rankSquareCoefficient S p (lineConfig ξ):=by
  unfold rankSquareCoefficient
  apply Finset.sum_congr rfl;intro z hz
  congr 1
  apply congrArg₂ (·+·)
  · congr 1
    have hx:lineSite (squeeze z)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_self _ _⟩
    have he:strictBetweenCount (palmOccupation (lineConfig η)) 0 z=
        strictBetweenCount (palmOccupation (lineConfig ξ)) 0 z:=by
      unfold strictBetweenCount
      apply Finset.sum_congr rfl
      intro a ha
      have hh:lineSite (squeeze a)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩))⟩
      unfold occupationInt palmOccupation lineConfig
      rw [h _ hh]
    unfold tagDirectionDrift lineConfig relTagRankIncrement at *
    have hx':η (lineSite (squeeze z))=ξ (lineSite (squeeze z)):=h _ hx
    rw [he,hx']
  · apply Finset.sum_congr rfl;intro a ha
    have ha':a∈rankBulkSites z:=bulkCrossSet_subset z ha
    have h1:lineSite (squeeze a)∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha',by simp⟩))⟩
    have h2:lineSite (squeeze (a+z))∈rankDriftSupport S:=Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha',by simp⟩))⟩
    unfold bulkGate lineConfig
    rw [h _ h1,h _ h2]
def rankSquareCoefficientObservable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(rankSquareCoefficient S p (lineConfig v.1):ℂ)) (rankSquareCoefficientBound S p)
    (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using rankSquareCoefficient_bound S p hp (lineConfig v.1)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankDriftSupport S,
      fun η ξ c h=>congrArg Complex.ofReal (rankSquareCoefficient_support S p η ξ h)⟩⟩
theorem rankSquareCoefficientObservable_apply (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (rankSquareCoefficientObservable S p hp).1 u=(rankSquareCoefficient S p (lineConfig u.1):ℂ):=rfl
theorem rankSquareCoefficientBound_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):0≤rankSquareCoefficientBound S p:=
  (abs_nonneg _).trans (rankSquareCoefficient_bound S p hp (fun _=>false))
theorem rankSquareCoefficientObservable_norm (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ‖rankSquareCoefficientObservable S p hp‖≤rankSquareCoefficientBound S p:=by
  apply lp.norm_le_of_forall_le (rankSquareCoefficientBound_nonneg S p hp)
  intro v;change ‖(rankSquareCoefficientObservable S p hp).1 v‖≤_
  rw [rankSquareCoefficientObservable_apply]
  simpa [Complex.norm_real,Real.norm_eq_abs] using rankSquareCoefficient_bound S p hp (lineConfig v.1)
#print axioms rankSquareCoefficient_bound
#print axioms rankSquareCoefficient_support
#print axioms rankSquareCoefficientObservable_apply
#print axioms rankSquareCoefficientBound_nonneg
#print axioms rankSquareCoefficientObservable_norm
end
end ASEP1D
