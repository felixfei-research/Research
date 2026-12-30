import ASEP1DLabTransformedWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def labArrowUpdate (η:ℤ→Bool) (u w:ℤ):ℤ→Bool:=
  if η u=true∧η (u+w)=false then ordinaryJump η u (u+w) else η
theorem relativeArrowRateAt_lab (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    relativeArrowRateAt S p b i a t=if actualLabOccupation S a t (tagPosition S a t+b)=true∧actualLabOccupation S a t (tagPosition S a t+b+i.val.1)=false then p i.val.1 else 0:=by
  rw [relativeArrowRateAt_physical S hS]
  unfold actualLabOccupation labOccupation
  rw [show tagPosition S a t+b-tagPosition S a t=b by ring,
      show tagPosition S a t+b+i.val.1-tagPosition S a t=b+i.val.1 by ring]
def labRateCutoff (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (K:ℕ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    φ (labArrowCoefficient S b i.val.1 F a t)*relativeArrowRateAt S p b i a t
def labTransformedGenerator (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (R L:ℤ) (η:ℤ→Bool):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑u∈Finset.Icc (-(R+L)) (R+L),p i.val.1*φ (F (labArrowUpdate η u i.val.1)-F η)
theorem labRateCutoff_reindexAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (hφ:φ 0=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀K:ℕ,
      labRateCutoff S p F φ a t K=
      ∑i:{z:Site//z∈embeddedSupport S},∑u∈Finset.Icc (tagPosition S a t-(K:ℤ)) (tagPosition S a t+(K:ℤ)),
      p i.val.1*φ (F (labArrowUpdate (actualLabOccupation S a t) u i.val.1)-F (actualLabOccupation S a t)):=by
  apply Eventually.of_forall;intro a
  intro t K
  unfold labRateCutoff
  apply Finset.sum_congr rfl;intro i hi
  let X:=tagPosition S a t
  let η:=actualLabOccupation S a t
  have hterm:∀b:ℤ,φ (labArrowCoefficient S b i.val.1 F a t)*relativeArrowRateAt S p b i a t=p i.val.1*φ (F (labArrowUpdate η (X+b) i.val.1)-F η):=by
    intro b
    rw [relativeArrowRateAt_lab S hS p b i a t]
    unfold labArrowCoefficient
    change φ (F (ordinaryJump η (X+b) (X+b+i.val.1))-F η)*
      (if η (X+b)=true∧η (X+b+i.val.1)=false then p i.val.1 else 0)=_
    by_cases h:η (X+b)=true∧η (X+b+i.val.1)=false
    · rw [if_pos h,mul_comm,labArrowUpdate,if_pos h]
    · rw [if_neg h,mul_zero]
      have he:labArrowUpdate η (X+b) i.val.1=η:=if_neg h
      rw [he,sub_self,hφ,mul_zero]
  simp_rw [hterm]
  apply Finset.sum_bij (fun b _=>X+b)
  · intro b hb
    rw [Finset.mem_Icc] at hb ⊢
    omega
  · intro b hb c hc h
    omega
  · intro u hu
    rw [Finset.mem_Icc] at hu
    refine ⟨u-X,?_,by omega⟩
    rw [Finset.mem_Icc];omega
  · intro b hb;rfl
#print axioms relativeArrowRateAt_lab
#print axioms labRateCutoff_reindexAE
end
end ASEP1D
