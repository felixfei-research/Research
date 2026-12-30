import ASEP1DLabGeneratingMovingBlockMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labPieceBackward_endZero (S:Finset ℤ) (p:ℤ→ℝ) (R:ℕ→ℤ) (L:ℤ) (F:ℕ→(ℤ→Bool)→ℝ) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (a:LabTrajectory):
    labPieceBackward S p R L F τ n (τ n) a=0:=by
  unfold labPieceBackward
  apply Finset.sum_eq_zero
  intro i hi
  rw [labTimeClip_above _ _ _ (hτ (Nat.le_succ i)) (hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))),labBackwardResidual_self]
theorem labPieceSymmetric_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    ρ*(∫a,(labPieceActual S (fun i=>labEnvGenerator S (lineSymRate p) (R i) L (F i)) τ n (τ n) a)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      labPieceEnergy S ρ hρ hρ1 p R L F τ n:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let X:=labPieceForward S p R L F τ n (τ n)
  let Y:=labPieceBackward S p R L F τ n (τ 0)
  let Q:=labPieceSymmetricIntegral S p R L F τ n (τ n)
  let Z:=labPieceActual S (fun i=>labEnvGenerator S (lineSymRate p) (R i) L (F i)) τ n (τ n)
  let E:=labPieceEnergy S ρ hρ hρ1 p R L F τ n
  have hX:Measurable X:=(labPieceForward_past S p R L F hM τ hτ n (τ n)).mono (labPast_le _) le_rfl
  have hY:Measurable Y:=(labPieceBackward_future S p R L F hM τ hτ n (τ 0)).mono (labFuture_le _) le_rfl
  have hXM:MemLp X 2 ν:=MemLp.of_bound hX.stronglyMeasurable.aestronglyMeasurable (labPieceBound S p R L C τ n) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labPieceForward_absBound S p hp R hR L (by omega) F C hC τ hτ n (τ n) a)
  have hYM:MemLp Y 2 ν:=MemLp.of_bound hY.stronglyMeasurable.aestronglyMeasurable (labPieceBound S (reversedLineRate p) R L C τ n) (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labPieceBackward_absBound S p hp R hR L (by omega) F C hC τ hτ n (τ 0) a)
  have hAE:∀ᵐa∂ν,2*Q a=-(X a+Y a):=by
    filter_upwards [labPieceSymmetric_identityAE S hS ρ hρ hρ1 p hp R hR L (by omega) hZ F hF hM C hC τ hτ n (τ n)] with a ha
    rw [labPieceBackward_endZero S p R L F τ hτ n a,sub_zero] at ha
    exact ha
  have hI:Integrable (fun a:LabTrajectory=>Q a^2) ν:=by
    have H:MemLp (fun a:LabTrajectory=>-(X a+Y a)/2) 2 ν:=by
      have H:MemLp (fun a:LabTrajectory=>-(X a+Y a)) 2 ν:=(hXM.add hYM).neg
      simpa only [div_eq_mul_inv,mul_comm,one_div,one_mul] using (H.const_mul (1/2:ℝ))
    have HI:Integrable (fun a:LabTrajectory=>(-(X a+Y a)/2)^2) ν:=by simpa only [pow_two] using H.integrable_mul H
    apply HI.congr
    filter_upwards [hAE] with a ha
    congr 1
    linarith
  have hE:(∫a,Q a^2∂ν)≤E:=by
    have hi:Integrable (fun a=>X a^2) ν:=by simpa only [pow_two] using hXM.integrable_mul hXM
    have hj:Integrable (fun a=>Y a^2) ν:=by simpa only [pow_two] using hYM.integrable_mul hYM
    have hle:∀ᵐa∂ν,Q a^2≤(X a^2+Y a^2)/2:=by
      filter_upwards [hAE] with a ha
      have he:Q a=-(X a+Y a)/2:=by linarith
      rw [he]
      nlinarith [sq_nonneg (X a-Y a)]
    calc
      _≤∫a,(X a^2+Y a^2)/2∂ν:=integral_mono_ae hI ((hi.add hj).div_const _) hle
      _=((∫a,X a^2∂ν)+(∫a,Y a^2∂ν))/2:=by rw [integral_div,integral_add hi hj]
      _≤E:=by linarith [labPieceForward_energy S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n,labPieceBackward_energy S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n]
  have hQM:Measurable Q:=labPieceSymmetric_measurable S p R L F hM τ hτ n (τ n)
  have hDom:=integral_mono_measure (particleLabLaw_dominated S ρ hρ hρ1 p hp) (Eventually.of_forall fun a=>sq_nonneg (Q a)) hI
  rw [integral_smul_measure,ENNReal.toReal_ofReal hρ.le,integral_map (labTrajectory_measurable S).aemeasurable ((hQM.pow_const 2).stronglyMeasurable.aestronglyMeasurable)] at hDom
  have hZA:∀ᵐa∂μ,Q (labTrajectory S a)=Z a:=labPieceActual_symTransferAE S hS ρ hρ hρ1 p hp R hR L (by omega) hZ F hF hM C hC τ hτ n (τ n)
  have hEq:(∫a,Q (labTrajectory S a)^2∂μ)=∫a,Z a^2∂μ:=integral_congr_ae (hZA.mono fun a ha=>by change Q (labTrajectory S a)^2=Z a^2;rw [ha])
  change ρ*(∫a,Z a^2∂μ)≤E
  rw [←hEq]
  exact hDom.trans hE
#print axioms labPieceBackward_endZero
#print axioms labPieceSymmetric_terminalL2
end
end ASEP1D
