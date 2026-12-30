import ASEP1DLabFutureProductFactor
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labMixtureBackward_futureProductDynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (l:List LabTimedTest) (hsort:l.Pairwise (fun x y=>x.1≤y.1))
    (hm:∀x∈l,Measurable x.2) (hb:∀x∈l,∀η,|x.2 η|≤1) (ht:∀x∈l,t≤x.1):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (labProductTest l) F s-
      labMixtureWeightedMean S ρ hρ hρ1 p hp (labProductTest l) F t=
    ∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp (labProductTest l) (labEnvGenerator S (reversedLineRate p) R L F) u.toNNReal :=by
  obtain ⟨P,hP,hPb,hPeq⟩:=labMixture_futureProductFactor S hS hSym ρ hρ hρ1 p hp hpos L hL hZ l hsort hm hb t ht
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  have htransfer(v:NNReal)(hv:v≤t)(E:(ℤ→Bool)→ℝ)(hE:Measurable E)(K:ℝ)(hK:∀η,|E η|≤K):
      labMixtureWeightedMean S ρ hρ hρ1 p hp (labProductTest l) E v=
        labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>P (a t)) E v:=by
    have H:=hPeq (fun a:LabTrajectory=>E (a v)) (hE.comp (labPast_eval t v hv)) K (fun a=>hK _)
    unfold labMixtureWeightedMean at H ⊢
    simpa only [mul_comm] using H
  let D:=labEnvGenerator S (reversedLineRate p) R L F
  have hD:Measurable D:=labEnvGenerator_measurable S _ R L F hM
  have hDb:=labEnvGenerator_bound S (reversedLineRate p) (fun z=>hp (-z)) R L hR (by linarith:0≤L) F C hC
  rw [htransfer s hst F hM C hC,htransfer t le_rfl F hM C hC]
  rw [labMixtureBackward_currentDynkin S hS hSym ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s t hst P hP 1 (by norm_num) hPb]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (show (s:ℝ)≤(t:ℝ) from hst)] at hv
  have hv0:0≤v:=s.2.trans hv.1
  have hvt:v.toNNReal≤t:=by exact_mod_cast (show (v.toNNReal:ℝ)≤(t:ℝ) by simpa [Real.coe_toNNReal v hv0] using hv.2)
  exact (htransfer v.toNNReal hvt D hD _ hDb).symm
#print axioms labMixtureBackward_futureProductDynkin
end
end ASEP1D
