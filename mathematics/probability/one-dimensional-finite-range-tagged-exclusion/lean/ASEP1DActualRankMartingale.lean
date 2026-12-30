import ASEP1DRankDriftAdapted
import ASEPFiniteRangeMarkedNaturalMartingaleLinear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualRankMartingale (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  actualRankAdapted S t a-actualRankDriftAdapted S p hp t a
theorem actualRankMartingale_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      actualRankMartingale S p hp t a=(↑(actualOrderRank S a t-actualOrderRank S a 0):ℝ)-actualRankDriftIntegral S p a 0 t:=by
  filter_upwards [actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualRankDriftAdapted_exactAllAE S ρ hρ hρ1 p hp] with a ha hd
  intro t;unfold actualRankMartingale;rw [ha t,hd t]
theorem actualRankMartingale_squareIntegrable (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):
    MemLp (actualRankMartingale S p hp t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>(↑(actualOrderRank S a t-actualOrderRank S a 0):ℝ)
  have hf:MemLp f 2 μ:=by
    rcases eq_or_lt_of_le (zero_le t) with h|h
    · subst t;simpa [f] using (MemLp.zero (μ:=μ) (p:=2) (ε:=ℝ))
    · exact (actualRankIncrement_meshL1 S hS ρ hρ hρ1 p hp hpos 0 t h).1
  have hg:MemLp (fun a=>actualRankDriftIntegral S p a 0 t) 2 μ:=MemLp.of_bound
    (actualRankDriftIntegral_measurable S p hp 0 t (zero_le _)).stronglyMeasurable.aestronglyMeasurable
    (rankDriftBound S p*|(t:ℝ)-(0:NNReal)|) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact actualRankDriftIntegral_bound S p hp a 0 t)
  have he:actualRankMartingale S p hp t=ᵐ[μ] (f-(fun a=>actualRankDriftIntegral S p a 0 t)):=by
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    exact ha t
  exact (memLp_congr_ae he).mpr (hf.sub hg)
theorem actualRankMartingale_natural (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z):
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (actualRankMartingale S p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hI:∀t,Integrable (actualRankMartingale S p hp t) μ:=fun t=>(actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).integrable (by norm_num)
  refine ⟨fun t=>(actualRankAdapted_measurable S t).sub (actualRankDriftAdapted_measurable S p hp t),hI,?_⟩
  intro s t hst B hB
  have H:=actualRank_naturalPast_compensation S hS ρ hρ hρ1 p hp hpos s t hst B hB
  have he:(fun a=>actualRankMartingale S p hp t a-actualRankMartingale S p hp s a)=ᵐ[μ]
    (fun a=>(↑(actualOrderRank S a t-actualOrderRank S a s):ℝ)-actualRankDriftIntegral S p a s t):=by
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha t,ha s]
    have H:=actualRankDriftIntegral_add S p hp a 0 s t
    push_cast
    linarith
  have h0:(∫a in B,actualRankMartingale S p hp t a-actualRankMartingale S p hp s a ∂μ)=0:=
    (integral_congr_ae he.restrict).trans H
  rw [integral_sub (hI t).integrableOn (hI s).integrableOn] at h0
  exact sub_eq_zero.mp h0
#print axioms actualRankMartingale_exactAllAE
#print axioms actualRankMartingale_squareIntegrable
#print axioms actualRankMartingale_natural
end
end ASEP1D
