import ASEP1DLabFieldCountMomentBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labFieldAt_bound (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):
    |labFieldAt S q a v|≤C:=by
  unfold labFieldAt
  split_ifs
  · exact hBq _ _
  · rwa [abs_zero]
theorem labFieldAt_sq (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):
    (labFieldAt S q a v)^2=labFieldAt S (fun u z=>(q u z)^2) a v:=by
  unfold labFieldAt
  split_ifs <;> simp
theorem labFieldTotal_intervalSum (S D:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (s t T:NNReal) (ht:t≤T) (hf:(labFieldJumpTimes S D a t).Finite) (hF:(labFieldJumpTimes S D a T).Finite):
    labFieldJumpTotal S D q a s t=∑v∈hF.toFinset,if s<v∧v≤t then labFieldAt S q a v else 0:=by
  unfold labFieldJumpTotal
  rw [dif_pos hf]
  have hsub:hf.toFinset⊆hF.toFinset:=by
    intro v hv
    obtain ⟨h0,hvt,hleg⟩:=(Set.Finite.mem_toFinset hf).mp hv
    exact (Set.Finite.mem_toFinset hF).mpr ⟨h0,hvt.trans ht,hleg⟩
  apply Finset.sum_subset hsub
  intro v hv hn
  apply if_neg
  intro h
  obtain ⟨h0,hvT,hleg⟩:=(Set.Finite.mem_toFinset hF).mp hv
  exact hn ((Set.Finite.mem_toFinset hf).mpr ⟨h0,h.2,hleg⟩)
theorem labFieldTotal_bound (S D:Finset ℤ) (q:ℤ→ℤ→ℝ) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (hf:(labFieldJumpTimes S D a t).Finite):
    |labFieldJumpTotal S D q a 0 t|≤C*labFieldCount S D a t:=by
  unfold labFieldJumpTotal
  rw [dif_pos hf,labFieldCount_eqCard S D a t hf]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑v∈hf.toFinset,C:=by
      apply Finset.sum_le_sum
      intro v hv
      split_ifs
      · exact labFieldAt_bound S q C hC hBq a v
      · rwa [abs_zero]
    _=_:=by simp [nsmul_eq_mul];ring
theorem labFieldAdapted_memLp2 (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (t:NNReal):
    MemLp (labFieldAdapted S q t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hM:=((labFieldAdapted_measurable S q t).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable (μ:=μ)
  apply (memLp_two_iff_integrable_sq hM).mpr
  have hI:= (labFieldCount_squareIntegrable S D hS ρ hρ hρ1 p hp hpos t).const_mul (C^2)
  apply hI.mono'
  · exact hM.pow 2
  · filter_upwards [labFieldAdapted_exactAE S D hS ρ hρ hρ1 p hp q hq,labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha hf
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ha t]
    have H:=labFieldTotal_bound S D q C hC hBq a t (hf D t)
    rw [←mul_pow]
    exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
theorem labFieldMartingale_memLp2 (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (t:NNReal):
    MemLp (labFieldMartingale S D p q t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hA:=labFieldAdapted_memLp2 S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq t
  have hD:MemLp (labFieldDriftAdapted S D p q t) 2 μ:=MemLp.of_bound ((labFieldDriftAdapted_measurable S D p q t).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labFieldDriftAdapted_bound S D p hp q hq C hC hBq t a)
  exact hA.sub hD
#print axioms labFieldAt_bound
#print axioms labFieldAt_sq
#print axioms labFieldTotal_intervalSum
#print axioms labFieldTotal_bound
#print axioms labFieldAdapted_memLp2
#print axioms labFieldMartingale_memLp2
end
end ASEP1D
