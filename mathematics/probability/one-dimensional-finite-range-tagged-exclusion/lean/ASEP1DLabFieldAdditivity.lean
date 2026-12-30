import ASEP1DLabFieldWeightedCurrent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labFieldJumpTotal_addAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀r s t:NNReal,r≤s→s≤t→
      labFieldJumpTotal S D q a r s+labFieldJumpTotal S D q a s t=labFieldJumpTotal S D q a r t:=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hf
  intro r s t hrs hst
  unfold labFieldJumpTotal
  rw [dif_pos (hf D s),dif_pos (hf D t),dif_pos (hf D t)]
  have hsub:(hf D s).toFinset⊆(hf D t).toFinset:=by
    intro v hv
    obtain ⟨hv0,hvs,hleg⟩:=(Set.Finite.mem_toFinset _).mp hv
    exact (Set.Finite.mem_toFinset _).mpr ⟨hv0,hvs.trans hst,hleg⟩
  have H:(∑v∈(hf D s).toFinset,if r<v∧v≤s then labFieldAt S q a v else 0)=
      ∑v∈(hf D t).toFinset,if r<v∧v≤s then labFieldAt S q a v else 0:=by
    apply Finset.sum_subset hsub
    intro v hv hn
    apply if_neg
    intro h
    obtain ⟨hv0,hvt,hleg⟩:=(Set.Finite.mem_toFinset _).mp hv
    exact hn ((Set.Finite.mem_toFinset _).mpr ⟨hv0,h.2,hleg⟩)
  rw [H,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hv:s<v
  · have hr:r<v:=hrs.trans_lt hv
    by_cases ht:v≤t <;> simp [hv,hr,not_le.mpr hv,ht]
  · have hs:v≤s:=le_of_not_gt hv
    have ht:v≤t:=hs.trans hst
    by_cases hr:r<v <;> simp [hv,hs,ht,hr]
theorem actualWeightedCurrent_intervalAE (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (w:ℤ→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→
      actualWeightedCurrent S V w a t-actualWeightedCurrent S V w a s=
        labFieldJumpTotal S (labCurrentSupport S V) (labCurrentField S V w) a s t:=by
  filter_upwards [actualWeightedCurrent_totalAE S V hS ρ hρ hρ1 p hp w,labFieldJumpTotal_addAE S (labCurrentSupport S V) hS ρ hρ hρ1 p hp (labCurrentField S V w)] with a h ha
  intro s t hst
  rw [h s,h t]
  linarith only [ha 0 s t (zero_le _) hst]
theorem actualWeightedCurrent_compensation (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (w:ℤ→ℝ) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    Integrable (fun a=>actualWeightedCurrent S V w a t-actualWeightedCurrent S V w a s) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,actualWeightedCurrent S V w a t-actualWeightedCurrent S V w a s∂pathLaw S ρ hρ hρ1 p hp)=
      (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labFieldRate S (labCurrentSupport S V) p (labCurrentField S V w) (actualLabOccupation S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp):=by
  have H:=labFieldJumpTotal_compensation S (labCurrentSupport S V) hS ρ hρ hρ1 p hp hpos (labCurrentField S V w) (labCurrentField_support S V w) (∑k∈V,|w k|) (Finset.sum_nonneg fun _ _=>abs_nonneg _) (labCurrentField_bound S V w) s t hst B hB
  have he:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,actualWeightedCurrent S V w a t-actualWeightedCurrent S V w a s=labFieldJumpTotal S (labCurrentSupport S V) (labCurrentField S V w) a s t:=by
    filter_upwards [actualWeightedCurrent_intervalAE S V hS ρ hρ hρ1 p hp w] with a h
    exact h s t hst
  exact ⟨H.1.congr (he.mono fun a ha=>ha.symm),(integral_congr_ae (ae_restrict_of_ae he)).trans H.2⟩
#print axioms labFieldJumpTotal_addAE
#print axioms actualWeightedCurrent_intervalAE
#print axioms actualWeightedCurrent_compensation
end
end ASEP1D
