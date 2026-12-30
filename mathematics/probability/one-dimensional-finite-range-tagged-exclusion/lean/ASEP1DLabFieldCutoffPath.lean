import ASEP1DLabFieldPhysicalJumpSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labFieldWeightedCountCutoff (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (K:ℕ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    relativeArrowWeightedCount S b i a s t (labFieldWeight S q b i.val.1 a)
theorem labFieldJumpWeight_sum_legal (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal) (K:ℕ)
    (u z:ℤ) (h:legalArrowAt S a v u z):
    (∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),labPhysicalFieldJumpWeight S b i q a v)=
    if |u-tagLeft S a v|≤(K:ℤ) then q u z else 0:=by
  let j:{z:Site//z∈embeddedSupport S}:=⟨lineSite z,Finset.mem_map.mpr ⟨z,h.1,rfl⟩⟩
  let b0:=u-tagLeft S a v
  have hj:j.val.1=z:=rfl
  have he:∀i:{z:Site//z∈embeddedSupport S},∀b:ℤ,legalArrowAt S a v (tagLeft S a v+b) i.val.1↔i=j∧b=b0:=by
    intro i b
    constructor
    · intro H
      have H1:=legalArrow_unique S a v (tagLeft S a v+b) i.val.1 u z H h
      refine ⟨?_,by unfold b0;omega⟩
      apply Subtype.ext
      rw [embeddedDirection_line S i,H1.2]
    · rintro ⟨rfl,rfl⟩
      rw [hj,show tagLeft S a v+b0=u by unfold b0;omega]
      exact h
  rw [Finset.sum_eq_single j]
  · by_cases hb:|b0|≤(K:ℤ)
    · have hm:b0∈Finset.Icc (-(K:ℤ)) (K:ℤ):=by rw [Finset.mem_Icc];exact abs_le.mp hb
      rw [Finset.sum_eq_single b0]
      · unfold labPhysicalFieldJumpWeight
        rw [if_pos ((he j b0).mpr ⟨rfl,rfl⟩)]
        rw [hj,show tagLeft S a v+b0=u by unfold b0;omega,if_pos hb]
      · intro b hb hne
        unfold labPhysicalFieldJumpWeight
        rw [if_neg (fun H=>hne ((he j b).mp H).2)]
      · exact fun H=>False.elim (H hm)
    · rw [Finset.sum_eq_zero]
      · exact (if_neg hb).symm
      · intro b hm
        unfold labPhysicalFieldJumpWeight
        apply if_neg
        intro H
        obtain ⟨_,rfl⟩:=(he j b).mp H
        exact hb (abs_le.mpr (Finset.mem_Icc.mp hm))
  · intro i hi hne
    apply Finset.sum_eq_zero;intro b hb
    unfold labPhysicalFieldJumpWeight
    rw [if_neg (fun H=>hne ((he i b).mp H).1)]
  · simp
def labFieldAt (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):ℝ:=
  if h:∃r:ℤ×ℤ,legalArrowAt S a v r.1 r.2 then q (Classical.choose h).1 (Classical.choose h).2 else 0
theorem labFieldAt_legal (S:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal) (u z:ℤ) (h:legalArrowAt S a v u z):
    labFieldAt S q a v=q u z:=by
  have H:∃r:ℤ×ℤ,legalArrowAt S a v r.1 r.2:=⟨(u,z),h⟩
  unfold labFieldAt
  rw [dif_pos H]
  obtain ⟨h1,h2⟩:=legalArrow_unique S a v _ _ u z (Classical.choose_spec H) h
  rw [h1,h2]
def labFieldJumpTotal (S:Finset ℤ) (D:Finset ℤ) (q:ℤ→ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  if h:(labFieldJumpTimes S D a t).Finite then
    ∑v∈h.toFinset,if s<v∧v≤t then labFieldAt S q a v else 0 else 0
theorem labFieldWeightedCountCutoff_interchangeAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (D:Finset ℤ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,∀hf:(labFieldJumpTimes S D a t).Finite,∀K:ℕ,
      labFieldWeightedCountCutoff S q a s t K=
      ∑v∈hf.toFinset,if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),labPhysicalFieldJumpWeight S b i q a v else 0:=by
  filter_upwards [labFieldRelativeWeighted_jumpSumAE S hS ρ hρ hρ1 p hp D q hq] with a ha
  intro s t hf K
  unfold labFieldWeightedCountCutoff
  simp_rw [ha _ _ s t hf]
  calc
    _=∑i:{z:Site//z∈embeddedSupport S},∑v∈hf.toFinset,∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),if s<v∧v≤t then labPhysicalFieldJumpWeight S b i q a v else 0:=by
      apply Finset.sum_congr rfl;intro i hi;rw [Finset.sum_comm]
    _=∑v∈hf.toFinset,∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),if s<v∧v≤t then labPhysicalFieldJumpWeight S b i q a v else 0:=by rw [Finset.sum_comm]
    _=_:=by
      apply Finset.sum_congr rfl;intro v hv;split_ifs with h
      · simp [h]
      · simp [h]
theorem labFieldWeightedCountCutoff_eventuallyAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (D:Finset ℤ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,
      ∀ᶠ K:ℕ in atTop,labFieldWeightedCountCutoff S q a s t K=labFieldJumpTotal S D q a s t:=by
  filter_upwards [labFieldWeightedCountCutoff_interchangeAE S hS ρ hρ hρ1 p hp D q hq,labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha hf0
  intro s t
  have hf:=hf0 D
  have H:∀v∈(hf t).toFinset,∀ᶠK:ℕ in atTop,
      (if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),labPhysicalFieldJumpWeight S b i q a v else 0)=
      (if s<v∧v≤t then labFieldAt S q a v else 0):=by
    intro v hv
    by_cases h:s<v∧v≤t
    · obtain ⟨_,_,u,hu,z,hz⟩:=(Set.Finite.mem_toFinset (hf t)).mp hv
      filter_upwards [eventually_ge_atTop (Int.natAbs (u-tagLeft S a v))] with K hK
      have hh:|u-tagLeft S a v|≤(K:ℤ):=by rw [←Int.natCast_natAbs];exact_mod_cast hK
      rw [if_pos h,if_pos h,labFieldJumpWeight_sum_legal S q a v K u z hz,if_pos hh,labFieldAt_legal S q a v u z hz]
    · exact Eventually.of_forall fun K=>by simp [h]
  have H':∀ᶠK:ℕ in atTop,∀v∈(hf t).toFinset,
      (if s<v∧v≤t then ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),labPhysicalFieldJumpWeight S b i q a v else 0)=
      (if s<v∧v≤t then labFieldAt S q a v else 0):=(Finset.eventually_all _).mpr H
  filter_upwards [H'] with K hK
  rw [ha s t (hf t) K,labFieldJumpTotal,dif_pos (hf t)]
  exact Finset.sum_congr rfl hK
#print axioms labFieldJumpWeight_sum_legal
#print axioms labFieldAt_legal
#print axioms labFieldWeightedCountCutoff_interchangeAE
#print axioms labFieldWeightedCountCutoff_eventuallyAE
end
end ASEP1D
