import ASEPFiniteRangeArbitraryCarrier
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedZeroRateCountPathAE (D:Finset Site) (hD:∀z∈D,z≠0)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site // z∈D}) (hi:p i=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,asepFiniteRangeMarkedCountRegularization D a t i=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have H(n:ℕ):∀ᵐa∂μ,asepFiniteRangeMarkedCountRegularization D a n i=0:=by
    have H0:=asepFiniteRangeMarkedCountInitialMoment D hD ρ hρ hρ1 p hp i (n:NNReal)
    rw [hi,zero_mul,mul_zero] at H0
    have hA:∀ᵐa∂μ,(asepFiniteRangeMarkedCountRegularization D a (n:NNReal) i:ℝ)=0:=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>Nat.cast_nonneg _)
        (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp i n)).mp H0
    filter_upwards [hA] with a ha
    exact_mod_cast ha
  have hA:∀ᵐa∂μ,∀n:ℕ,asepFiniteRangeMarkedCountRegularization D a n i=0:=ae_all_iff.mpr H
  filter_upwards [hA] with a ha
  intro t
  obtain ⟨n,hn⟩:=exists_nat_ge t
  exact Nat.eq_zero_of_le_zero ((asepFiniteRangeMarkedCountRegularizationMono D a hn i).trans (ha n).le)

theorem asepFiniteRangeCarrierAddedCountZeroAE (S:Finset Site) (hS:∀z∈S,z≠0)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg,
      ∀i:{z:Site // z∈D},i.val∉S→∀t:NNReal,asepFiniteRangeMarkedCountRegularization D a t i=0:=by
  intro D q
  rw [ae_all_iff]
  intro i
  by_cases h:i.val∈S
  · filter_upwards [] with a hn t
    exact False.elim (hn h)
  · filter_upwards [asepFiniteRangeMarkedZeroRateCountPathAE D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg i (asepFiniteRangeCarrierAddedRateZero S p hp hpos i.val h)] with a ha
    exact fun _=>ha

#print axioms asepFiniteRangeMarkedZeroRateCountPathAE
#print axioms asepFiniteRangeCarrierAddedCountZeroAE
end
end ASEPTwoPin
