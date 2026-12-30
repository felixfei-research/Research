import ASEP1DLabPhysicalFieldWeight
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labFieldJumpTimes (S:Finset ℤ) (D:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (T:NNReal):Set NNReal:=
    {t|0<t∧t≤T∧∃u∈D,∃z:ℤ,legalArrowAt S a t u z}
theorem labFieldJumpTimes_finiteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀D:Finset ℤ,∀T:NNReal,(labFieldJumpTimes S D a T).Finite:=by
  filter_upwards [actualLabFiniteJumpsAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp] with a hf hr
  intro D T
  apply ((hf T).2 D).subset
  rintro t ⟨ht,htT,u,hu,z,h⟩
  refine ⟨htT,u,hu,?_⟩
  have hL:∃b:Bool,leftConstantAt (fun s=>actualLabOccupation S a s u) t b:=by
    obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 u t ht
    exact ⟨b,l,hl,hb⟩
  apply (localHasJump_iff_leftValue _ _ hL).mpr
  change actualLabOccupation S a t u≠labLeft S a t u
  rw [legalArrow_departure S a t u z h,h.2.2.1]
  decide
def labPhysicalFieldJumpWeight (S:Finset ℤ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (q:ℤ→ℤ→ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):ℝ:=
  if legalArrowAt S a v (tagLeft S a v+b) i.val.1 then q (tagLeft S a v+b) i.val.1 else 0
theorem labFieldRelativeWeighted_jumpSumAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (D:Finset ℤ) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b:ℤ,∀i:{z:Site//z∈embeddedSupport S},∀s t:NNReal,∀hf:(labFieldJumpTimes S D a t).Finite,
      relativeArrowWeightedCount S b i a s t (labFieldWeight S q b i.val.1 a)=
      ∑v∈hf.toFinset,if s<v∧v≤t then labPhysicalFieldJumpWeight S b i q a v else 0:=by
  have HB:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b w:ℤ,
    ((∀t:NNReal,0<t→∃r,leftConstantAt (actualRelativeBulkRecord S b w a) t r)∧
      ∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualRelativeBulkRecord S b w a v=actualRelativeBulkRecord S b w a t)∧
      ∀t:NNReal,(actualRelativeBulkJumpTimes S b w a t).Finite:=by
    rw [ae_all_iff];intro b;rw [ae_all_iff];intro w
    exact (actualRelativeBulkRecord_locallyRegAE S ρ hρ hρ1 p hp b w).and (actualRelativeBulkJumpTimes_finiteAE S ρ hρ hρ1 p hp b w)
  have HT:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀i:{z:Site//z∈embeddedSupport S},
      (∀t:NNReal,0<t→∃r,leftConstantAt (tagArrowCount S i a) t r)∧
      ∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→tagArrowCount S i a v=tagArrowCount S i a t:=by
    rw [ae_all_iff];exact tagArrowCount_locallyRegAE S ρ hρ hρ1 p hp
  filter_upwards [labFieldWeight_regAE S hS ρ hρ hρ1 p hp q,HB,HT,actualRelativeBulkScore_physicalAE S hS ρ hρ hρ1 p hp,actualTagArrowScore_physicalAE S hS ρ hρ hρ1 p hp] with a hc hb ht' hbulk htag
  intro b i s t hf
  let g:=labFieldWeight S q b i.val.1 a
  have hleft:∀v:NNReal,0<v→localLeftValue g v=q (tagLeft S a v+b) i.val.1:=fun v hv=>localLeftValue_eq _ _ ((hc b i.val.1).1 v hv)
  let f:=fun v=>if s<v∧v≤t then labPhysicalFieldJumpWeight S b i q a v else 0
  have hzero:∀v:NNReal,v∉hf.toFinset→f v=0:=by
    intro v hv
    unfold f labPhysicalFieldJumpWeight
    split_ifs with H H'
    · apply hq
      intro hD
      exact hv ((Set.Finite.mem_toFinset hf).mpr ⟨pos_of_gt H.1,H.2,tagLeft S a v+b,hD,i.val.1,H'⟩)
    · rfl
    · rfl
  by_cases hb0:b=0
  · subst b
    have hT:=ht' i
    have hfin:(actualTagArrowJumpTimes S i a t).Finite:=localJumps_finite _ (fun v hv=>by obtain ⟨c,l,hl,h⟩:=hT.1 v hv;exact ⟨l,hl,c,h⟩) hT.2 t
    unfold relativeArrowWeightedCount actualTagArrowWeightedCount
    rw [if_pos rfl,dif_pos hfin]
    have hterm:∀v∈hfin.toFinset,(if s<v∧v≤t then localLeftValue g v*actualTagArrowScore S i a v else 0)=f v:=by
      intro v hv
      unfold f labPhysicalFieldJumpWeight
      split_ifs with H H'
      · rw [hleft v (pos_of_gt H.1),htag v (pos_of_gt H.1) i,if_pos (by simpa only [add_zero] using H'),mul_one]
      · rw [htag v (pos_of_gt H.1) i,if_neg (by simpa only [add_zero] using H'),mul_zero]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_eq_of_zero_symmDiff _ _ f (fun v _=>hzero v)
    intro v hv hn
    unfold f labPhysicalFieldJumpWeight
    split_ifs with H H'
    · have hN:¬localHasJump (tagArrowCount S i a) v:=fun h=>hn ((Set.Finite.mem_toFinset hfin).mpr ⟨H.2,h⟩)
      have hE:actualTagArrowScore S i a v=0:=by
        unfold actualTagArrowScore
        exact sub_eq_zero.mpr (not_ne_iff.mp (fun h=>hN ((localHasJump_iff_leftValue _ _ (hT.1 v (pos_of_gt H.1))).mpr h)))
      rw [htag v (pos_of_gt H.1) i,if_pos (by simpa only [add_zero] using H')] at hE
      norm_num at hE
    · rfl
    · rfl
  · have hB:=hb b i.val.1
    have hfin:=hB.2 t
    unfold relativeArrowWeightedCount actualRelativeBulkWeightedCount
    rw [if_neg hb0,dif_pos hfin]
    have hterm:∀v∈hfin.toFinset,(if s<v∧v≤t then localLeftValue g v*actualRelativeBulkScore S b i.val.1 a v else 0)=f v:=by
      intro v hv
      unfold f labPhysicalFieldJumpWeight
      split_ifs with H H'
      · rw [hleft v (pos_of_gt H.1),hbulk v (pos_of_gt H.1) b i.val.1 hb0,if_pos H',mul_one]
      · rw [hbulk v (pos_of_gt H.1) b i.val.1 hb0,if_neg H',mul_zero]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_eq_of_zero_symmDiff _ _ f (fun v _=>hzero v)
    intro v hv hn
    unfold f labPhysicalFieldJumpWeight
    split_ifs with H H'
    · have hN:¬localHasJump (actualRelativeBulkRecord S b i.val.1 a) v:=fun h=>hn ((Set.Finite.mem_toFinset hfin).mpr ⟨H.2,h⟩)
      have hE:actualRelativeBulkScore S b i.val.1 a v=0:=by
        unfold actualRelativeBulkScore
        have hEq:actualRelativeBulkRecord S b i.val.1 a v=localLeftValue (actualRelativeBulkRecord S b i.val.1 a) v:=not_ne_iff.mp (fun h=>hN ((localHasJump_iff_leftValue _ _ (hB.1.1 v (pos_of_gt H.1))).mpr h))
        rw [←hEq,relativeBulkRecordTest_self]
      rw [hbulk v (pos_of_gt H.1) b i.val.1 hb0,if_pos H'] at hE
      norm_num at hE
    · rfl
    · rfl
#print axioms labFieldJumpTimes_finiteAE
#print axioms labFieldRelativeWeighted_jumpSumAE
end
end ASEP1D
