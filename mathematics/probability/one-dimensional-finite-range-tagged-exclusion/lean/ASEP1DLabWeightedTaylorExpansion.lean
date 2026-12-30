import ASEP1DGenericTaylorPolynomial
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem labMixtureTaylorExpansion (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s:NNReal) (g:LabTrajectory→ℝ) (hg:@Measurable _ _ (labPast s) _ g) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K):
    ∀n m:ℕ,∀F:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      ∀t:NNReal,s≤t→
      |labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-
      realTaylorPolynomial (fun k=>labMixtureWeightedMean S ρ hρ hρ1 p hp g (labIterGenerator S p L m k F) s) n ((t:ℝ)-(s:ℝ))|≤
        K*C*(ambientTaylorRate S p L)^n*ambientTaylorCoeff m n*((t:ℝ)-(s:ℝ))^n:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  intro n
  induction n with
  | zero=>
    intro m F hF hM C hC t hst
    simp only [realTaylorPolynomial,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,ambientTaylorCoeff_zero,mul_one]
    exact labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK F C hC t
  | succ n ih=>
    intro m F hF hM C hC t hst
    have hL0:0≤L:=by omega
    let R:=ambientRadius L m
    let G:=labEnvGenerator S p R L F
    let C':=B*((m+1:ℕ):ℝ)*C
    have hC':∀η,|G η|≤C':=labTaylorGenerator_bound S p hp L hL m F C hC
    have hG:labPhysicalSupport (ambientRadius L (m+1)) G:=by
      rw [←ambientRadius_succ]
      exact labEnvGenerator_support S p R L hL0 hZ F hF
    have hGM:Measurable G:=labEnvGenerator_measurable S p R L F hM
    let a:=fun k=>labMixtureWeightedMean S ρ hρ hρ1 p hp g (labIterGenerator S p L m k F) s
    let b:=fun k=>labMixtureWeightedMean S ρ hρ hρ1 p hp g (labIterGenerator S p L (m+1) k G) s
    have hab:(fun k=>a (k+1))=b:=by
      funext k;unfold a b G R
      rw [labIterGenerator_succ_first]
    have H:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L (ambientRadius_nonneg L hL0 m) hL0 hZ F hF hM C hC s t hst g hg K hK hgK
    let f:=labMixtureWeightedMean S ρ hρ hρ1 p hp g G
    have hI:=boundedTime_intervalIntegrable f (labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp g (hg.mono (labPast_le s) le_rfl) K hK hgK G hGM C' hC') (K*C') (labMixtureWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK G C' hC') s t
    have hP:Continuous (fun v:ℝ=>realTaylorPolynomial b n (v-(s:ℝ))):=(realTaylorPolynomial_continuous b n).comp (continuous_id.sub continuous_const)
    have hIP:=hP.intervalIntegrable (μ:=volume) (s:ℝ) (t:ℝ)
    change |labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-realTaylorPolynomial a (n+1) ((t:ℝ)-(s:ℝ))|≤_
    rw [realTaylorPolynomial_succ_integral,hab]
    have h0:a 0=labMixtureWeightedMean S ρ hρ hρ1 p hp g F s:=rfl
    rw [h0]
    have he:labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-(labMixtureWeightedMean S ρ hρ hρ1 p hp g F s+∫v in (s:ℝ)..(t:ℝ),realTaylorPolynomial b n (v-(s:ℝ)))=
        ∫v in (s:ℝ)..(t:ℝ),(f v.toNNReal-realTaylorPolynomial b n (v-(s:ℝ))) :=by
      rw [intervalIntegral.integral_sub hI hIP]
      change labMixtureWeightedMean S ρ hρ hρ1 p hp g F t-(labMixtureWeightedMean S ρ hρ hρ1 p hp g F s+_)=(∫v in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp g G v.toNNReal)-_
      linarith
    rw [he]
    have Hpoly:∀v∈Set.Icc (s:ℝ) (t:ℝ),|f v.toNNReal-realTaylorPolynomial b n (v-(s:ℝ))|≤(K*C'*B^n*ambientTaylorCoeff (m+1) n)*(v-(s:ℝ))^n:=by
      intro v hv
      have hv0:0≤v:=s.2.trans hv.1
      have hvS:s≤v.toNNReal:=by rw [←Real.toNNReal_coe (r:=s)];exact Real.toNNReal_mono hv.1
      have H:=ih (m+1) G hG hGM C' hC' v.toNNReal hvS
      rw [Real.coe_toNNReal _ hv0] at H
      exact H
    apply (integral_abs_power_bound (s:ℝ) (t:ℝ) (NNReal.coe_le_coe.mpr hst) _ (hI.sub hIP) _ n Hpoly).trans_eq
    change (K*C'*B^n*ambientTaylorCoeff (m+1) n)*((t:ℝ)-(s:ℝ))^(n+1)/(n+1:ℝ)=
      K*C*B^(n+1)*ambientTaylorCoeff m (n+1)*((t:ℝ)-(s:ℝ))^(n+1)
    rw [←ambientTaylorCoeff_succ m n]
    unfold C'
    push_cast
    rw [pow_succ]
    ring
#print axioms labMixtureTaylorExpansion
end
end ASEP1D
