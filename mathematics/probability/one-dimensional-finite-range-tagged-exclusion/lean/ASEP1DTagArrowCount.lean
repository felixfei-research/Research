import ASEP1DActualAmbientBulkWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def tagArrowCount (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  (asepFiniteRangeMarkedCountRegularization (embeddedSupport S) a t i:ℝ)
def actualTagArrowCount (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  tagArrowCount S i a t-tagArrowCount S i a s
def actualTagArrowRateAt (S:Finset ℤ) (p:ℤ→ℝ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  asepFiniteRangeMarkedRate (embeddedSupport S) (embeddedRate p) i (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a t)
def actualTagArrowRateIntegral (S:Finset ℤ) (p:ℤ→ℝ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):ℝ:=
  ∫v in (s:ℝ)..(t:ℝ),actualTagArrowRateAt S p i a v.toNNReal
theorem tagArrowCount_monotone (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    Monotone (tagArrowCount S i a):=by
  intro s t h
  unfold tagArrowCount
  exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono (embeddedSupport S) a h i
theorem tagArrowCount_locallyRegAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site//z∈embeddedSupport S}):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (tagArrowCount S i a) t b)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→tagArrowCount S i a v=tagArrowCount S i a t):=by
  filter_upwards [asepFiniteRangeMarkedExactTagJumpAE (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha
  constructor
  · intro t ht
    obtain ⟨c,L,⟨l,hl,hc⟩,hL,hj⟩:=ha t ht
    refine ⟨(c i:ℝ),l,hl,fun v hv hvt=>?_⟩
    unfold tagArrowCount;rw [hc v hv hvt]
  · intro t
    obtain ⟨r,hr,hc⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant (embeddedSupport S) a t
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    unfold tagArrowCount;rw [hc v hv hvt]
theorem actualTagArrowCount_integrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site//z∈embeddedSupport S}) (s t:NNReal):
    Integrable (fun a=>actualTagArrowCount S i a s t) (pathLaw S ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedCountIntegrable (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp) i t).sub
  (asepFiniteRangeMarkedCountIntegrable (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp) i s)
theorem actualTagArrowRateIntegral_eq (S:Finset ℤ) (p:ℤ→ℝ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t):
    actualTagArrowRateIntegral S p i a s t=asepFiniteRangeMarkedIntegratedRate (embeddedSupport S) (embeddedRate p) i s (t-s) a:=by
  let d:=t-s
  have ht:s+d=t:=add_tsub_cancel_of_le hst
  unfold actualTagArrowRateIntegral asepFiniteRangeMarkedIntegratedRate
  rw [←ht,NNReal.coe_add,add_tsub_cancel_left]
  change (∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),actualTagArrowRateAt S p i a v.toNNReal)=∫v in 0..(d:ℝ),actualTagArrowRateAt S p i a (s+v.toNNReal)
  rw [←show (∫v in 0..(d:ℝ),actualTagArrowRateAt S p i a ((s:ℝ)+v).toNNReal)=∫v in (s:ℝ)..((s:ℝ)+(d:ℝ)),actualTagArrowRateAt S p i a v.toNNReal from by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a:=0) (b:=(d:ℝ)) (fun v:ℝ=>actualTagArrowRateAt S p i a v.toNNReal) (s:ℝ)]
  apply intervalIntegral.integral_congr;intro v hv
  rw [uIcc_of_le (show (0:ℝ)≤(d:ℝ) from d.2)] at hv
  dsimp only
  rw [Real.toNNReal_add (r:=(s:ℝ)) (p:=v) s.2 hv.1,Real.toNNReal_coe]
theorem actualTagArrow_naturalPast_compensation (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site//z∈embeddedSupport S}) (s t:NNReal) (hst:s≤t) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualTagArrowCount S i a s t-actualTagArrowRateIntegral S p i a s t ∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  have H:=asepFiniteRangeMarkedNaturalPastCompensation (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp) i s (t-s) B hB
  simp_rw [actualTagArrowRateIntegral_eq S p i _ s t hst]
  unfold asepFiniteRangeMarkedCompensatedIncrement at H
  rw [add_tsub_cancel_of_le hst] at H
  exact H
#print axioms tagArrowCount_monotone
#print axioms tagArrowCount_locallyRegAE
#print axioms actualTagArrowCount_integrable
#print axioms actualTagArrowRateIntegral_eq
#print axioms actualTagArrow_naturalPast_compensation
end
end ASEP1D
