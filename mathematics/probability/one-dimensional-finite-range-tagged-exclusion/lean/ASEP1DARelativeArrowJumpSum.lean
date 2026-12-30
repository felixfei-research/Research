import ASEP1DRelativeArrowWeightedIntegrable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem Finset.sum_eq_of_zero_symmDiff {α:Type*} [DecidableEq α] (U V:Finset α) (f:α→ℝ)
    (hU:∀x∈U,x∉V→f x=0) (hV:∀x∈V,x∉U→f x=0):
    ∑x∈U,f x=∑x∈V,f x:=by
  calc
    _=∑x∈U∪V,f x:=Finset.sum_subset (Finset.subset_union_left) (fun x hx hn=>hV x ((Finset.mem_union.mp hx).resolve_left hn) hn)
    _=_:=(Finset.sum_subset (Finset.subset_union_right) (fun x hx hn=>hU x ((Finset.mem_union.mp hx).resolve_right hn) hn)).symm
def ambientJumpWeight (S:Finset ℤ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):ℝ:=
  if legalArrowAt S a v (tagLeft S a v+b) i.val.1 then φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v) else 0
theorem actualRelativeArrowWeightedCount_jumpSumAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b:ℤ,∀i:{z:Site//z∈embeddedSupport S},∀s t:NNReal,∀hf:(actualAmbientCylinderJumpTimes S F a t).Finite,
      ∀φ:ℝ→ℝ,φ 0=0→
      relativeArrowWeightedCount S b i a s t (fun v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v))=
      ∑v∈hf.toFinset,if s<v∧v≤t then ambientJumpWeight S b i F φ a v else 0:=by
  have Hreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀b:ℤ,∀i:{z:Site//z∈embeddedSupport S},
    (∀t:NNReal,0<t→leftConstantAt (ambientArrowCoefficient S b i.val.1 F a) t (ambientArrowCoefficientBefore S b i.val.1 F a t)):=by
    rw [ae_all_iff];intro b;rw [ae_all_iff];intro i
    filter_upwards [ambientArrowCoefficient_locallyRegAE S hS ρ hρ hρ1 p hp b i.val.1 R L hR hL (hZ _ (embeddedDirection_mem S i)) F hF] with a ha
    exact ha.1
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
  filter_upwards [Hreg,HB,HT,ambientArrowCoefficientAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualAmbientCylinder_locallyRegAE S hS ρ hρ hρ1 p hp R F hF,
    actualAmbientCylinder_jumpAE S hS ρ hρ hρ1 p hp F,actualRelativeBulkScore_physicalAE S hS ρ hρ hρ1 p hp,actualTagArrowScore_physicalAE S hS ρ hρ hρ1 p hp] with a hc hb ht' he hFreg hFjump hbulk htag
  intro b i s t hf φ hφ
  let g:=fun v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v)
  have hleft:∀v:NNReal,0<v→localLeftValue g v=φ (ambientArrowCoefficientBefore S b i.val.1 F a v):=by
    intro v hv
    obtain ⟨l,hl,h⟩:=hc b i v hv
    apply localLeftValue_eq
    refine ⟨l,hl,fun u hu huv=>?_⟩
    unfold g;rw [he u b i.val.1 F,h u hu huv]
  have hcoef:∀v:NNReal,0<v→legalArrowAt S a v (tagLeft S a v+b) i.val.1→
      φ (ambientArrowCoefficientBefore S b i.val.1 F a v)=φ (actualAmbientCylinder S F a v-ambientCylinderBefore S F a v):=by
    intro v hv h
    have H:tagLeft S a v+b-tagLeft S a v=b:=by omega
    rw [hFjump v hv |>.2 _ _ h,H]
  let f:=fun v=>if s<v∧v≤t then ambientJumpWeight S b i F φ a v else 0
  have hzero:∀v:NNReal,v∉hf.toFinset→f v=0:=by
    intro v hv
    unfold f ambientJumpWeight
    split_ifs with H H'
    · have hN:¬localHasJump (actualAmbientCylinder S F a) v:=fun h=>hv ((Set.Finite.mem_toFinset hf).mpr ⟨H.2,h⟩)
      have hE:actualAmbientCylinder S F a v=ambientCylinderBefore S F a v:=by
        by_contra hne
        apply hN
        rw [localHasJump_iff_leftValue _ _ ⟨_,hFreg.1 v (pos_of_gt H.1)⟩,localLeftValue_eq _ _ (hFreg.1 v (pos_of_gt H.1))]
        exact hne
      rw [hE,sub_self,hφ]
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
      unfold f ambientJumpWeight
      split_ifs with H H'
      · rw [hleft v (pos_of_gt H.1),htag v (pos_of_gt H.1) i,if_pos (by simpa only [add_zero] using H'),mul_one,hcoef v (pos_of_gt H.1) H']
      · rw [htag v (pos_of_gt H.1) i,if_neg (by simpa only [add_zero] using H'),mul_zero]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_eq_of_zero_symmDiff _ _ f (fun v _=>hzero v)
    intro v hv hn
    unfold f ambientJumpWeight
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
      unfold f ambientJumpWeight
      split_ifs with H H'
      · rw [hleft v (pos_of_gt H.1),hbulk v (pos_of_gt H.1) b i.val.1 hb0,if_pos H',mul_one,hcoef v (pos_of_gt H.1) H']
      · rw [hbulk v (pos_of_gt H.1) b i.val.1 hb0,if_neg H',mul_zero]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    apply Finset.sum_eq_of_zero_symmDiff _ _ f (fun v _=>hzero v)
    intro v hv hn
    unfold f ambientJumpWeight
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
#print axioms Finset.sum_eq_of_zero_symmDiff
#print axioms actualRelativeArrowWeightedCount_jumpSumAE
end
end ASEP1D
