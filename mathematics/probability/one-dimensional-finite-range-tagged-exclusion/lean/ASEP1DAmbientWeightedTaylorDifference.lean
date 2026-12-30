import ASEP1DAmbientWeightedDynkinFubini
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientWeightedMean_taylorBound (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s:NNReal) (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K)
    (hs:∀m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      ambientWeightedMean S ρ hρ hρ1 p hp g F s=0):
    ∀n m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      ∀t:NNReal,s≤t→
      |ambientWeightedMean S ρ hρ hρ1 p hp g F t|≤
        K*C*(ambientTaylorRate S p L)^n*ambientTaylorCoeff m n*((t:ℝ)-(s:ℝ))^n:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  intro n
  induction n with
  | zero=>
    intro m F hF hM C hC t hst
    rw [pow_zero,pow_zero,ambientTaylorCoeff_zero,mul_one,mul_one,mul_one]
    exact ambientWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK F C hC t
  | succ n ih=>
    intro m F hF hM C hC t hst
    have hL0:0≤L:=by omega
    let R:=ambientRadius L m
    let G:=orderEnvGenerator S p R L F
    let C':=B*((m+1:ℕ):ℝ)*C
    have hC':∀η,|G η|≤C':=ambientTaylorGenerator_bound S p hp L hL m F C hC
    have hG:orderPhysicalSupport (ambientRadius L (m+1)) G:=by
      rw [←ambientRadius_succ]
      exact orderEnvGenerator_support S p R L hL0 hZ F hF
    have hGM:Measurable G:=orderEnvGenerator_measurable S p R L F hM
    have hsF:=hs m F hF hM C hC
    have H:=ambientWeightedMean_Dynkin S hS ρ hρ hρ1 p hp hpos R L (ambientRadius_nonneg L hL0 m) hL0 hZ F hF hM C hC s t hst g hg K hK hgK
    rw [hsF,sub_zero] at H
    rw [H]
    let f:=ambientWeightedMean S ρ hρ hρ1 p hp g G
    have hI:=boundedTime_intervalIntegrable f (ambientWeightedMean_measurable S ρ hρ hρ1 p hp g (hg.mono (asepFiniteRangeMarkedNaturalPastLE _ s)).measurable G hGM) (K*C') (ambientWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK G C' hC') s t
    have Hpoly:∀v∈Set.Icc (s:ℝ) (t:ℝ),|f v.toNNReal|≤(K*C'*B^n*ambientTaylorCoeff (m+1) n)*(v-(s:ℝ))^n:=by
      intro v hv
      have hv0:0≤v:=s.2.trans hv.1
      have hvS:s≤v.toNNReal:=by rw [←Real.toNNReal_coe (r:=s)];exact Real.toNNReal_mono hv.1
      have H:=ih (m+1) G hG hGM C' hC' v.toNNReal hvS
      rw [Real.coe_toNNReal _ hv0] at H
      exact H
    apply (integral_abs_power_bound (s:ℝ) (t:ℝ) (NNReal.coe_le_coe.mpr hst) (fun v=>f v.toNNReal) hI (K*C'*B^n*ambientTaylorCoeff (m+1) n) n Hpoly).trans_eq
    change (K*C'*B^n*ambientTaylorCoeff (m+1) n)*((t:ℝ)-(s:ℝ))^(n+1)/(n+1:ℝ)=
      K*C*B^(n+1)*ambientTaylorCoeff m (n+1)*((t:ℝ)-(s:ℝ))^(n+1)
    rw [←ambientTaylorCoeff_succ m n]
    unfold C'
    push_cast
    rw [pow_succ]
    ring
#print axioms ambientWeightedMean_taylorBound
end
end ASEP1D
