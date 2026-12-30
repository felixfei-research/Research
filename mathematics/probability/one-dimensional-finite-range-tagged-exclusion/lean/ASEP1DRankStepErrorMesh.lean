import ASEP1DActualRankJumpSquareL1
import ASEP1DRankAdaptedProcess
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def actualRankStepErrorMesh (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  if (8*(∑z∈S,p z))*(rankMeshWidth s t n:ℝ)≤1/2 then
    ∑i∈Finset.range (n+1), |actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) (i+1)) a-
      actualRankAdapted S (rankMeshTime s (rankMeshWidth s t n) i) a-
      actualRankStepSigned S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n)| else 0
theorem actualRankStepErrorMesh_measurable (S:Finset ℤ) (p:ℤ→ℝ) (s t:NNReal) (n:ℕ):
    Measurable (actualRankStepErrorMesh S p s t n):=by
  unfold actualRankStepErrorMesh
  split_ifs
  · apply Finset.measurable_sum;intro i hi
    simp_rw [←Real.norm_eq_abs]
    apply Measurable.norm
    exact ((((actualRankAdapted_measurable S _).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).sub
      ((actualRankAdapted_measurable S _).mono (asepFiniteRangeMarkedNaturalPastLE _ _))).measurable.sub ((rankStepTest_jointMeasurable S).comp ((asepFiniteRangeMarkedJointRegularizationMeasurable _ _).prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable _ _))))
  · exact measurable_const
theorem actualRankStepErrorMesh_eventuallyZero (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,actualRankStepErrorMesh S p s t n a=0:=by
  filter_upwards [actualRankStepSmallIntervalAE S hS ρ hρ hρ1 p hp,actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a hstep hA
  obtain ⟨d,hd,H⟩:=hstep t
  filter_upwards [rankMeshWidth_small s t hst d hd] with n hn
  unfold actualRankStepErrorMesh
  split_ifs
  · let τ:=rankMeshTime s (rankMeshWidth s t n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    have he:τ (n+1)=t:=rankMeshTime_end s t hst n
    apply Finset.sum_eq_zero
    intro i hi
    have hs:=hτ (Nat.le_succ i)
    have ht:τ (i+1)≤t:=by rw [←he];exact hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hwidth:(τ (i+1):ℝ)-(τ i:ℝ)<d:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
    have hr:=H (τ i) (τ (i+1)) hs ht hwidth
    have he':τ (i+1)=τ i+rankMeshWidth s t n:=rankMeshTime_succ s _ i
    change |actualRankAdapted S (τ (i+1)) a-actualRankAdapted S (τ i) a-actualRankStepSigned S a (τ i) (rankMeshWidth s t n)|=0
    rw [hA _,hA _,actualRankStepSigned,←he',hr]
    push_cast
    rw [show (↑(actualOrderRank S a (τ (i+1))):ℝ)-↑(actualOrderRank S a 0)-(↑(actualOrderRank S a (τ i))-↑(actualOrderRank S a 0))-(↑(actualOrderRank S a (τ (i+1)))-↑(actualOrderRank S a (τ i)))=0 by ring,abs_zero]
  · rfl
theorem actualRankStepErrorMesh_boundAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀n:ℕ,
      |actualRankStepErrorMesh S p s t n a|≤(actualRankJumpWeight S a s t abs:ℝ)+rankValidAbsMeshSum S p s t n a:=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a hreg hfin hA
  intro n
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  let f:=actualOrderRank S a
  let J:Finset NNReal:=(hfin t).toFinset
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have H:=finiteJumpSet_mesh_abs_bound f t τ hτ (n+1) he.le J hreg.1 hreg.2 hJ
  rw [h0,he] at H
  have hV:(∑i∈Finset.range (n+1),|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|)≤(actualRankJumpWeight S a s t abs:ℝ):=by
    unfold actualRankJumpWeight;rw [dif_pos (hfin t)];exact_mod_cast H
  have hnV:0≤(actualRankJumpWeight S a s t abs:ℝ):=(Finset.sum_nonneg fun _ _=>abs_nonneg _).trans hV
  unfold actualRankStepErrorMesh rankValidAbsMeshSum
  split_ifs with hsmall
  · rw [abs_of_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _)]
    calc
      _≤∑i∈Finset.range (n+1), (|(f (τ (i+1)):ℝ)-(f (τ i):ℝ)|+actualRankStepAbs S a (τ i) (rankMeshWidth s t n)):=by
        apply Finset.sum_le_sum;intro i hi
        change |actualRankAdapted S (τ (i+1)) a-actualRankAdapted S (τ i) a-actualRankStepSigned S a (τ i) (rankMeshWidth s t n)|≤_
        rw [hA _,hA _]
        push_cast
        rw [show (↑(f (τ (i+1))):ℝ)-↑(f 0)-(↑(f (τ i))-↑(f 0))=(↑(f (τ (i+1))):ℝ)-↑(f (τ i)) by ring]
        exact abs_sub _ _
      _≤_:=by rw [Finset.sum_add_distrib];exact add_le_add_right hV _
  · rw [abs_zero,add_zero];exact hnV
#print axioms actualRankStepErrorMesh_measurable
#print axioms actualRankStepErrorMesh_eventuallyZero
#print axioms actualRankStepErrorMesh_boundAE
end
end ASEP1D
