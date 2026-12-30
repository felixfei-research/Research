import ASEP1DLabTaylorGeneratorBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labMixtureMean_taylorBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s:NNReal) (hs:Measure.map (fun ζ:NNReal→ℤ→Bool=>ζ s) (labMixtureLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1):
    ∀n m:ℕ,∀F:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      ∀t:NNReal,s≤t→
      |labMixtureMean S ρ hρ hρ1 p hp F t-palmMean ρ hρ hρ1 F|≤
        2*C*(ambientTaylorRate S p L)^n*ambientTaylorCoeff m n*((t:ℝ)-(s:ℝ))^n:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  intro n
  induction n with
  | zero=>
    intro m F hF hM C hC t hst
    rw [pow_zero,pow_zero,ambientTaylorCoeff_zero,mul_one,mul_one,mul_one]
    exact (abs_sub _ _).trans (by linarith [labMixtureMean_bound S ρ hρ hρ1 p hp F C hC t,palmMean_bound ρ hρ hρ1 F C hC])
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
    have hPG:palmMean ρ hρ hρ1 G=0:=labEnvGenerator_invariant ρ hρ hρ1 S hS p R L (ambientRadius_nonneg L hL0 m) hL0 hZ F hF hM C hC
    have hsF:labMixtureMean S ρ hρ hρ1 p hp F s=palmMean ρ hρ hρ1 F:=by
      unfold labMixtureMean palmMean
      rw [←integral_map (show Measurable (fun ζ:NNReal→ℤ→Bool=>ζ s) from measurable_pi_apply s).aemeasurable hM.aestronglyMeasurable,hs]
    have H:=labMixtureMean_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L (ambientRadius_nonneg L hL0 m) hL0 hZ F hF hM C hC s t hst
    rw [hsF] at H
    rw [H]
    let f:=labMixtureMean S ρ hρ hρ1 p hp G
    have hI:=boundedTime_intervalIntegrable f (labMixtureMean_measurable S ρ hρ hρ1 p hp G hGM C' hC') C' (labMixtureMean_bound S ρ hρ hρ1 p hp G C' hC') s t
    have Hpoly:∀v∈Set.Icc (s:ℝ) (t:ℝ),|f v.toNNReal|≤(2*C'*B^n*ambientTaylorCoeff (m+1) n)*(v-(s:ℝ))^n:=by
      intro v hv
      have hv0:0≤v:=s.2.trans hv.1
      have hvS:s≤v.toNNReal:=by rw [←Real.toNNReal_coe (r:=s)];exact Real.toNNReal_mono hv.1
      have H:=ih (m+1) G hG hGM C' hC' v.toNNReal hvS
      rw [hPG,sub_zero,Real.coe_toNNReal _ hv0] at H
      exact H
    apply (integral_abs_power_bound (s:ℝ) (t:ℝ) (NNReal.coe_le_coe.mpr hst) (fun v=>f v.toNNReal) hI (2*C'*B^n*ambientTaylorCoeff (m+1) n) n Hpoly).trans_eq
    change (2*C'*B^n*ambientTaylorCoeff (m+1) n)*((t:ℝ)-(s:ℝ))^(n+1)/(n+1:ℝ)=
      2*C*B^(n+1)*ambientTaylorCoeff m (n+1)*((t:ℝ)-(s:ℝ))^(n+1)
    rw [←ambientTaylorCoeff_succ m n]
    unfold C'
    push_cast
    rw [pow_succ]
    ring
#print axioms labMixtureMean_taylorBound
end
end ASEP1D
