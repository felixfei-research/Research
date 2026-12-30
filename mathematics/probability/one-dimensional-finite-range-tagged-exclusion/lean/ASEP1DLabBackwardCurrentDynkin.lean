import ASEP1DLabReversePairShift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labMixtureBackward_currentDynkin (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t) (G:(ℤ→Bool)→ℝ) (hGM:Measurable G) (K:ℝ) (hK:0≤K) (hGK:∀η,|G η|≤K):
    labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>G (a t)) F s-
      labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>G (a t)) F t=
    ∫u in (s:ℝ)..(t:ℝ),labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>G (a t)) (labEnvGenerator S (reversedLineRate p) R L F) u.toNNReal :=by
  let q:=reversedLineRate p
  have hq:∀z,0≤q z:=fun z=>hp (-z)
  have hpos':0<∑z∈S,q z:=by unfold q;rw [reversedLineRate_sum S hSym p];exact hpos
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 q hq
  let D:=labEnvGenerator S q R L F
  have hD:Measurable D:=labEnvGenerator_measurable S q R L F hM
  let m:=fun u=>labMixtureWeightedMean S ρ hρ hρ1 p hp (fun a=>G (a t)) u
  let n:=fun u=>labMixtureWeightedMean S ρ hρ hρ1 q hq (fun a=>G (a 0)) u
  have hpair(v:NNReal)(hv:v≤t)(E:(ℤ→Bool)→ℝ)(hE:Measurable E):m E v=n E (t-v):=by
    have H:=labPair_integral μ ν v t (t-v) 0 (labMixture_reversePairShift S hS hSym ρ hρ hρ1 p hp hpos L hL hZ v t hv) E G hE hGM
    unfold m n labMixtureWeightedMean
    simpa only [mul_comm] using H
  have H:=labMixtureWeightedMean_Dynkin S hS hSym ρ hρ hρ1 q hq hpos' R L hR (by linarith:0≤L) hZ F hF hM C hC 0 (t-s) (zero_le _) (fun a=>G (a 0)) (hGM.comp (labPast_eval 0 0 le_rfl)) K hK (fun a=>hGK _)
  change n F (t-s)-n F 0=∫u in (0:ℝ)..((t-s:NNReal):ℝ),n D u.toNNReal at H
  have hpairt:=hpair t le_rfl F hM
  rw [tsub_self] at hpairt
  change m F s-m F t=∫u in (s:ℝ)..(t:ℝ),m D u.toNNReal
  rw [hpair s hst F hM,hpairt,H]
  rw [NNReal.coe_sub hst]
  calc
    _ = ∫u in (s:ℝ)..(t:ℝ),n D ((t:ℝ)-u).toNNReal:=by
      simpa only [sub_self] using (intervalIntegral.integral_comp_sub_left (fun v=>n D v.toNNReal) (t:ℝ) (a:=(s:ℝ)) (b:=(t:ℝ))).symm
    _ = _:=by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (show (s:ℝ)≤(t:ℝ) from hst)] at hu
      have hu0:0≤u:=s.2.trans hu.1
      have htu:0≤(t:ℝ)-u:=sub_nonneg.mpr hu.2
      have hut:u.toNNReal≤t:=by exact_mod_cast (show (u.toNNReal:ℝ)≤(t:ℝ) by simpa [Real.coe_toNNReal u hu0] using hu.2)
      change n D ((t:ℝ)-u).toNNReal=m D u.toNNReal
      rw [hpair u.toNNReal hut D hD]
      have e:((t:ℝ)-u).toNNReal=t-u.toNNReal:=by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ htu,NNReal.coe_sub hut,Real.coe_toNNReal _ hu0]
      rw [e]
#print axioms labMixtureBackward_currentDynkin
end
end ASEP1D
