import ASEP1DLabShiftDifference
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labShiftDifference_taylorBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s r a:NNReal) (g h:LabTrajectory→ℝ)
    (hg:@Measurable _ _ (labPast s) _ g)
    (hh:@Measurable _ _ (labPast r) _ h) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K)
    (hs:∀m:ℕ,∀F:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      labShiftDifference S ρ hρ hρ1 p hp s r g h F a=0):
    ∀n m:ℕ,∀F:(ℤ→Bool)→ℝ,labPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→
      ∀t:NNReal,a≤t→
      |labShiftDifference S ρ hρ hρ1 p hp s r g h F t|≤
        2*K*C*(ambientTaylorRate S p L)^n*ambientTaylorCoeff m n*((t:ℝ)-(a:ℝ))^n:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  intro n
  induction n with
  | zero=>
    intro m F hF hM C hC t hst
    rw [pow_zero,pow_zero,ambientTaylorCoeff_zero,mul_one,mul_one,mul_one]
    exact labShiftDifference_bound S ρ hρ hρ1 p hp s r g h K hK hgK hhK F C hC t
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
    have hsF:=hs m F hF hM C hC
    have H:=labShiftDifference_Dynkin S hS hSym ρ hρ hρ1 p hp hpos R L (ambientRadius_nonneg L hL0 m) hL0 hZ F hF hM C hC s r a t hst g h hg hh K hK hgK hhK
    rw [hsF,sub_zero] at H
    rw [H]
    let f:=labShiftDifference S ρ hρ hρ1 p hp s r g h G
    have hI:=boundedTime_intervalIntegrable f (labShiftDifference_measurable S ρ hρ hρ1 p hp s r g h (hg.mono (labPast_le s) le_rfl) (hh.mono (labPast_le r) le_rfl) K hK hgK hhK G hGM C' hC') (2*K*C') (labShiftDifference_bound S ρ hρ hρ1 p hp s r g h K hK hgK hhK G C' hC') a t
    have Hpoly:∀v∈Set.Icc (a:ℝ) (t:ℝ),|f v.toNNReal|≤(2*K*C'*B^n*ambientTaylorCoeff (m+1) n)*(v-(a:ℝ))^n:=by
      intro v hv
      have hv0:0≤v:=a.2.trans hv.1
      have hvS:a≤v.toNNReal:=by rw [←Real.toNNReal_coe (r:=a)];exact Real.toNNReal_mono hv.1
      have H:=ih (m+1) G hG hGM C' hC' v.toNNReal hvS
      rw [Real.coe_toNNReal _ hv0] at H
      exact H
    apply (integral_abs_power_bound (a:ℝ) (t:ℝ) (NNReal.coe_le_coe.mpr hst) (fun v=>f v.toNNReal) hI (2*K*C'*B^n*ambientTaylorCoeff (m+1) n) n Hpoly).trans_eq
    change (2*K*C'*B^n*ambientTaylorCoeff (m+1) n)*((t:ℝ)-(a:ℝ))^(n+1)/(n+1:ℝ)=
      2*K*C*B^(n+1)*ambientTaylorCoeff m (n+1)*((t:ℝ)-(a:ℝ))^(n+1)
    rw [←ambientTaylorCoeff_succ m n]
    unfold C'
    push_cast
    rw [pow_succ]
    ring
#print axioms labShiftDifference_taylorBound
end
end ASEP1D
