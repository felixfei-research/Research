import ASEP1DAmbientTransformedWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientRateCutoff (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (K:ℕ):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑b∈Finset.Icc (-(K:ℤ)) (K:ℤ),
    φ (ambientArrowCoefficientAdapted S b i.val.1 F a t)*relativeArrowRateAt S p b i a t
def ambientTransformedGenerator (S:Finset ℤ) (p:ℤ→ℝ) (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (R L:ℤ) (η:ℤ→Bool):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},∑u∈Finset.Icc (-(R+L)) (R+L),p i.val.1*φ (F (orderArrowUpdate η u i.val.1)-F η)
theorem ambientRateCutoff_reindexAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(ℤ→Bool)→ℝ) (φ:ℝ→ℝ) (hφ:φ 0=0):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀K:ℕ,
      ambientRateCutoff S p F φ a t K=
      ∑i:{z:Site//z∈embeddedSupport S},∑u∈Finset.Icc (ambientTagOffset S a t-(K:ℤ)) (ambientTagOffset S a t+(K:ℤ)),
      p i.val.1*φ (F (orderArrowUpdate (actualAmbientOrderEnv S a t) u i.val.1)-F (actualAmbientOrderEnv S a t)):=by
  filter_upwards [ambientArrowCoefficientAdapted_exactAllAE S hS ρ hρ hρ1 p hp,relativeArrowRateAt_ambientAE S hS ρ hρ hρ1 p hp] with a he hr
  intro t K
  unfold ambientRateCutoff
  apply Finset.sum_congr rfl;intro i hi
  let X:=ambientTagOffset S a t
  let η:=actualAmbientOrderEnv S a t
  have hterm:∀b:ℤ,φ (ambientArrowCoefficientAdapted S b i.val.1 F a t)*relativeArrowRateAt S p b i a t=p i.val.1*φ (F (orderArrowUpdate η (X+b) i.val.1)-F η):=by
    intro b
    rw [he t b i.val.1 F,hr t b i]
    unfold ambientArrowCoefficient
    change φ (F (orderArrowUpdate η (X+b) i.val.1)-F η)*
      (if palmOccupation η (X+b)=true∧palmOccupation η (X+b+i.val.1)=false then p i.val.1 else 0)=_
    by_cases h:palmOccupation η (X+b)=true∧palmOccupation η (X+b+i.val.1)=false
    · rw [if_pos h,mul_comm]
    · rw [if_neg h,mul_zero]
      have he:orderArrowUpdate η (X+b) i.val.1=η:=if_neg h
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
#print axioms ambientRateCutoff_reindexAE
end
end ASEP1D
