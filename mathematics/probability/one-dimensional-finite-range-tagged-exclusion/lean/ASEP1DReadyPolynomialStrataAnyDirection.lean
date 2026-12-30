import ASEP1DReadyPolynomialStrata
import ASEP1DReadyStratumBoundsAnyDirection
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem readyPolynomialStrata_energy_general (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (z₀:ℤ) (h1:z₀∈S) (hp1:0<p z₀)
    (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (Q:ℕ) (hQ:2*L<(Q:ℤ))
    (a h:NNReal) (ha:0<a) (hh:0<h) (hsmall:anchorReadyGeneratorBound S p Q L*(h:ℝ)≤1/2)
    (ha1:12≤p z₀*(a:ℝ)) (ha2:4≤|∑z∈S,p z*(z:ℝ)| *(a:ℝ))
    (d:LineL2 ρ hρ hρ1) (A B C:ℝ) (hA0:0≤A) (hB0:0≤B) (hC0:0≤C)
    (hA:(∫η in anchorVacancySet (Q:ℤ),(d η)^2 ∂palmMeasure ρ hρ hρ1)≤A)
    (hBC:∀t:NNReal,(lineEndpointNorm false S hS ρ hρ hρ1 p hp hpos d t)^2≤ B*(t:ℝ)+C*(t:ℝ)^2):
    ∀N≥Q,
      (∫η in largeGapStratum N,(d η)^2∂palmMeasure ρ hρ hρ1)≤readyPolynomialConstant a h A B C*((N:ℝ)+1)^6∧
      (∫η in (if 0<∑z∈S,p z*(z:ℝ) then rightFrontStratum Q N (2*N+1) else leftFrontStratum Q N (2*N+1)),(d η)^2∂palmMeasure ρ hρ hρ1)≤
        readyPolynomialConstant a h A B C*((N:ℝ)+1)^6:=by
  intro N hN
  let K:=2*N+1
  let R:=K+L.natAbs
  let T:=readyHorizon a N
  have hT:0<T:=by unfold T readyHorizon;positivity
  have hK: N<K:=by unfold K;omega
  have hK2:2*N≤K:=by unfold K;omega
  have hR: (K:ℤ)+L≤R:=by unfold R;omega
  have hR2:R≤2*K:=by unfold R K;omega
  have hQR:Q≤K:=by unfold K;omega
  have hTime:4*(N:ℝ)*(2*K-N)≤p z₀*(T:ℝ):=by
    change 4*(N:ℝ)*(2*(K:ℝ)-N)≤_
    rw [show (T:ℝ)=(a:ℝ)*((N:ℝ)+1)^2 from readyHorizon_coe a N]
    have H:=mul_le_mul_of_nonneg_right ha1 (sq_nonneg ((N:ℝ)+1))
    have HK:(K:ℝ)=2*(N:ℝ)+1:=by unfold K;push_cast;ring
    rw [HK]
    nlinarith only [H,show 0≤(N:ℝ) by positivity]
  have hPoly:=readyPolynomialBound a h hh A B C hA0 hB0 hC0 N
  refine ⟨(largeGapStratum_energy_general S hS ρ hρ hρ1 p hp hpos z₀ h1 hp1 L hL hZ Q N K R hQ hN hK hK2 hR hR2 T h hT hh hsmall hTime d A B C hA hBC).trans hPoly,?_⟩
  let m:=∑z∈S,p z*(z:ℝ)
  have hm:m≠0:=by intro H;change 4≤|m| *(a:ℝ) at ha2;rw [H,abs_zero,zero_mul] at ha2;linarith
  have hTime2:4*(N:ℝ)≤|m| *(T:ℝ):=by
    rw [show (T:ℝ)=(a:ℝ)*((N:ℝ)+1)^2 from readyHorizon_coe a N]
    change 4≤|m| *(a:ℝ) at ha2
    have H:=mul_le_mul_of_nonneg_right ha2 (sq_nonneg ((N:ℝ)+1))
    nlinarith only [H,sq_nonneg (N:ℝ),show 0≤(N:ℝ) by positivity]
  change (∫η in (if 0<m then rightFrontStratum Q N K else leftFrontStratum Q N K),(d η)^2∂palmMeasure ρ hρ hρ1)≤_
  by_cases hm0:0<m
  · rw [if_pos hm0,abs_of_pos hm0] at *
    exact (rightFrontStratum_energy S hS ρ hρ hρ1 p hp hpos hm0 L hL hZ Q N K K hQ hQR hK hK2 le_rfl T h hT hh hsmall hTime2 d A B C hA hBC).trans hPoly
  · have hm':m<0:=lt_of_le_of_ne (le_of_not_gt hm0) hm
    rw [if_neg hm0,abs_of_neg hm'] at *
    exact (leftFrontStratum_energy S hS ρ hρ hρ1 p hp hpos hm' L hL hZ Q N K K hQ hQR hK hK2 le_rfl T h hT hh hsmall hTime2 d A B C hA hBC).trans hPoly
#print axioms readyPolynomialStrata_energy_general
end
end ASEP1D
