import ASEP1DLabFieldAdditivity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labFieldRelativeMesh (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (n:ℕ):ℝ:=
  ∑j∈Finset.range (n+1),
    labFieldWeight S q b i.val.1 a (rankMeshTime 0 (rankMeshWidth 0 t n) j)*
    (if b=0 then actualTagArrowCount S i a (rankMeshTime 0 (rankMeshWidth 0 t n) j) (rankMeshTime 0 (rankMeshWidth 0 t n) (j+1))
    else relativeBulkCountTest S b i.val.1 (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime 0 (rankMeshWidth 0 t n) j))
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (rankMeshTime 0 (rankMeshWidth 0 t n) (j+1))))
theorem labFieldRelativeMesh_adapted (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (t:NNReal) (n:ℕ):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (fun a=>labFieldRelativeMesh S q b i a t n):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  unfold labFieldRelativeMesh
  apply Finset.measurable_sum
  intro j hj
  let τ:=rankMeshTime 0 (rankMeshWidth 0 t n)
  have hT:τ (n+1)=t:=rankMeshTime_end 0 t (zero_le _) n
  have h1:τ (j+1)≤t:=by rw [←hT];unfold τ rankMeshTime;gcongr;exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h2:τ j≤t:=(show τ j≤τ (j+1) by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le _)).trans h1
  have hW:Measurable (fun a=>labFieldWeight S q b i.val.1 a (τ j)):=((labFieldWeight_adapted S q b i.val.1 (τ j)).measurable).mono (asepFiniteRangeMarkedNaturalPastMono (embeddedSupport S) h2) le_rfl
  change Measurable (fun a=>labFieldWeight S q b i.val.1 a (τ j)*(if b=0 then actualTagArrowCount S i a (τ j) (τ (j+1)) else relativeBulkCountTest S b i.val.1 (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (τ j)) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (τ (j+1)))))
  apply hW.mul
  by_cases hb:b=0
  · simp only [hb,if_true]
    unfold actualTagArrowCount tagArrowCount
    have htagX:Measurable (fun x:ASEPFiniteRangeMarkedState (embeddedSupport S)=>(x.2 i:ℝ)):=(measurable_of_countable (fun c:ℕ=>(c:ℝ))).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (htagX.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h1)).sub (htagX.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h2))
  · simp only [hb,if_false]
    exact (relativeBulkCountTest_jointMeasurable S b i.val.1).comp ((asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h2).prodMk (asepFiniteRangeMarkedNaturalPastEvaluation _ t _ h1))
theorem labFieldRelativeMesh_eventualAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      ∀ᶠn:ℕ in atTop,labFieldRelativeMesh S q b i a t n=relativeArrowWeightedCount S b i a 0 t (labFieldWeight S q b i.val.1 a):=by
  filter_upwards [labFieldWeight_regAE S hS ρ hρ hρ1 p hp q,tagArrowCount_locallyRegAE S ρ hρ hρ1 p hp i,actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b i.val.1,actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b i.val.1] with a hG hT hB hf
  intro t
  let g:=labFieldWeight S q b i.val.1 a
  have hg1:∀v:NNReal,0<v→∃r,leftConstantAt g v r:=fun v hv=>⟨_,(hG b i.val.1).1 v hv⟩
  have hg2:= (hG b i.val.1).2
  by_cases hb:b=0
  · have h:=actualTagArrowWeightedPartition_eventuallyExact S i a 0 t (zero_le _) g hT.1 hT.2 hg1 hg2
    filter_upwards [h] with n hn
    unfold labFieldRelativeMesh relativeArrowWeightedCount
    simp only [hb,if_true]
    simpa [actualTagArrowWeightedPartition,g,hb] using hn
  · let f:=actualRelativeBulkRecord S b i.val.1 a
    let J:Finset NNReal:=(hf t).toFinset
    have hJ:∀v:NNReal,v∈J↔v≤t∧localHasJump f v:=fun v=>Set.Finite.mem_toFinset (hf t)
    let ψ:=relativeBulkRecordTest S b i.val.1
    have H:=weightedPairMesh_eventuallyExact f g 0 t (zero_le _) hB.1 hB.2 hg1 hg2 J hJ ψ (relativeBulkRecordTest_self S b i.val.1)
    filter_upwards [H] with n hn
    unfold labFieldRelativeMesh relativeArrowWeightedCount actualRelativeBulkWeightedCount
    rw [if_neg hb,dif_pos (hf t)]
    simp only [hb,if_false]
    change _=∑v∈J,if 0<v∧v≤t then localLeftValue g v*ψ (localLeftValue f v) (f v) else 0
    rw [←hn]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    symm
    exact relativeBulkRecordTest_exact S b i.val.1 _ _
#print axioms labFieldRelativeMesh_adapted
#print axioms labFieldRelativeMesh_eventualAE
end
end ASEP1D
