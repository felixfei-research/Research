import ASEP1DGeneratingNearestBranch
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem nearest_rankZeroFixedAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hNear:∀z∈S,0<p z→z=1∨z= -1) (t:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,actualOrderRank S a t=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  have hD(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):actualRankDriftIntegral S p a s t=0:=by
    unfold actualRankDriftIntegral actualRankDriftAt
    simp_rw [nearest_rankDrift_zero S p hp hNear]
    simp
  have hCoeff(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal):actualRankSquareCoefficientIntegral S p a s t=0:=by
    unfold actualRankSquareCoefficientIntegral actualRankSquareCoefficientAt
    simp_rw [nearest_rankSquareCoefficient_zero S p hp hNear]
    simp
  have H:=actualRankMartingaleSquareIncrement_energy S hS ρ hρ hρ1 p hp hpos 0 t (zero_le _) univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at H
  simp_rw [hCoeff,integral_zero] at H
  have h0:∀ᵐa∂μ,actualRankMartingale S p hp 0 a=0:=by
    filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp] with a ha
    rw [ha 0,hD,sub_self]
    norm_num
  have H0:(∫a,(actualRankMartingale S p hp 0 a)^2∂μ)=0:=integral_eq_zero_of_ae (h0.mono fun a ha=>by change (actualRankMartingale S p hp 0 a)^2=0;rw [ha];norm_num)
  change (∫a,(actualRankMartingale S p hp t a)^2∂μ)-(∫a,(actualRankMartingale S p hp 0 a)^2∂μ)=0 at H
  rw [H0,sub_zero] at H
  have hL:=actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t
  have hI:Integrable (fun a=>(actualRankMartingale S p hp t a)^2) μ:=(memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have hZ:∀ᵐa∂μ,(actualRankMartingale S p hp t a)^2=0:=(integral_eq_zero_iff_of_nonneg (fun a=>sq_nonneg _) hI).mp H
  filter_upwards [hZ,actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp,actualOrderRank_initial S ρ hρ hρ1 p hp] with a ha he hi
  rw [he t,hD,hi,sub_zero,sub_zero] at ha
  exact_mod_cast (sq_eq_zero_iff.mp ha)
theorem nearest_rankZeroAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hNear:∀z∈S,0<p z→z=1∨z= -1):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualOrderRank S a t=0:=by
  have hRat:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀q:ℚ,actualOrderRank S a ((q:ℝ).toNNReal)=0:=ae_all_iff.mpr fun q=>nearest_rankZeroFixedAE S hS ρ hρ hρ1 p hp hpos hNear _
  filter_upwards [hRat,actualRankLocallyRegAE S hS ρ hρ hρ1 p hp] with a hq hr
  intro t
  obtain ⟨r,hr0,hr1⟩:=hr.2 t
  have htr:(t:ℝ)<(r:ℝ):=by exact_mod_cast hr0
  obtain ⟨q,htq,hqr⟩:=exists_rat_btwn htr
  have hq0:0≤(q:ℝ):=(NNReal.coe_nonneg t).trans htq.le
  have H1:t≤(q:ℝ).toNNReal:=by exact_mod_cast (show (t:ℝ)≤((q:ℝ).toNNReal:ℝ) by rw [Real.coe_toNNReal _ hq0];exact htq.le)
  have H2:(q:ℝ).toNNReal<r:=by exact_mod_cast (show ((q:ℝ).toNNReal:ℝ)<(r:ℝ) by rw [Real.coe_toNNReal _ hq0];exact hqr)
  exact (hr1 _ H1 H2).symm.trans (hq q)
#print axioms nearest_rankZeroFixedAE
#print axioms nearest_rankZeroAllAE
end
end ASEP1D
