import ASEP1DLineSymmetricCylinderMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem lineSymmetricRate_positive (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z):
    0<∑z∈S,lineSymRate p z:=by
  have H:∑z∈S,p z≤∑z∈S,2*lineSymRate p z:=Finset.sum_le_sum (fun z hz=>by unfold lineSymRate;linarith [hp (-z)])
  rw [←Finset.mul_sum] at H
  linarith
theorem lineSymmetricDual_approxCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (ε:ℝ) (hε:0≤ε)
    (hDual:∀G:LineCylinderSpace,|inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)|≤ε*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖)
    (d:ℝ) (hd:0<d):
    ∃G:LineCylinderSpace,
      ‖lineCylinderToLp ρ hρ hρ1 (F+lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G)‖<d∧
      ‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖^2<4*ε^2+d:=by
  let B:=lineCylinderToLp ρ hρ hρ1
  let b:=B F
  let q:=lineSymRate p
  have hq:=lineSymRate_nonneg p hp
  have hqp:=lineSymmetricRate_positive S p hp hpos
  let P:=lineGeneratorLinear true S hS q hq L (by omega) hZ
  let C:=2*ε^2
  let lam:ℝ:=(d/(4*(ε+1)))^2
  have hlam:0<lam:=by unfold lam;positivity
  obtain ⟨a,ha,he⟩:=lineTrueResolvent_exists true S hS ρ hρ hρ1 q hq hqp L hL hZ lam hlam b (Submodule.le_topologicalClosure _ ⟨F,rfl⟩)
  let u:=a.1
  have hEq:a.2=lam•u-b:=by change lam•u-a.2=b at he;rw [←he];abel
  have hu:(u,lam•u-b)∈(lineGeneratorGraph true S hS q hq L (by omega) hZ ρ hρ hρ1).topologicalClosure:=by rw [←hEq];exact ha
  have hClosed:(inner ℝ b u)^2≤ε^2*(-2*inner ℝ u (lam•u-b)):=by
    let J:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={x|(inner ℝ b x.1)^2≤ε^2*(-2*inner ℝ x.1 x.2)}
    have hJ:IsClosed J:=isClosed_le ((continuous_const.inner continuous_fst).pow 2) (continuous_const.mul (continuous_const.mul (continuous_fst.inner continuous_snd)))
    apply closure_minimal _ hJ hu
    intro x hx
    obtain ⟨G,rfl⟩:=hx
    change (inner ℝ b (B G))^2≤ε^2*(-2*inner ℝ (B G) (B (P G)))
    rw [←lineMarkedJump_pairSymmetric ρ hρ hρ1 S hS hsym p hp hpos L (by omega) hZ G G,real_inner_self_eq_norm_sq,←mul_pow,←sq_abs (inner ℝ b _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDual G) 2
  have hE0:inner ℝ u (lam•u-b)≤0:=lineClosedGraph_dissipative true S hS ρ hρ hρ1 q hq hqp L (by omega) hZ _ hu
  have hE:lam*‖u‖^2-inner ℝ u (lam•u-b)≤C:=by
    have H:inner ℝ b u=lam*‖u‖^2-inner ℝ u (lam•u-b):=by rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm b u];ring
    have hh:0≤lam*‖u‖^2:=by positivity
    rw [H] at hClosed
    change _≤2*ε^2
    by_contra! hn
    have HP:0<lam*‖u‖^2-inner ℝ u (lam•u-b):=(by positivity:0≤2*ε^2).trans_lt hn
    have HM:=mul_pos HP (sub_pos.mpr hn)
    nlinarith only [hClosed,hh,hE0,HM,mul_nonneg (sq_nonneg ε) hh]
  have hm:‖lam•u‖≤d/2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow]
    have H:lam*‖u‖^2≤2*ε^2:=by unfold C at hE;linarith
    have H1:=mul_le_mul_of_nonneg_left H hlam.le
    have h1:lam*(2*ε^2)≤(d/2)^2:=by
      unfold lam
      rw [div_pow,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity:0<(4*(ε+1))^2)).2
      -- normalize cancellation via a direct product inequality
      nlinarith [mul_nonneg (sq_nonneg d) (show 0≤2*ε^2+8*ε+4 by positivity)]
    nlinarith only [H1,h1]
  obtain ⟨G,hG⟩:=lineGraphCylinderApproximation true S hS ρ hρ hρ1 q hq L (by omega) hZ _ hu
  have hG1:Tendsto (fun n=>B (G n)) atTop (𝓝 u):=continuous_fst.continuousAt.tendsto.comp hG
  have hG2:Tendsto (fun n=>B (P (G n))) atTop (𝓝 (lam•u-b)):=continuous_snd.continuousAt.tendsto.comp hG
  have hLim:Tendsto (fun n=>‖B (F+P (G n))‖) atTop (𝓝 ‖lam•u‖):=by
    have H: Tendsto (fun n=>b+B (P (G n))) atTop (𝓝 (b+(lam•u-b))):=tendsto_const_nhds.add hG2
    rw [show b+(lam•u-b)=lam•u by abel] at H
    simpa only [map_add] using H.norm
  have hEn:Tendsto (fun n=>‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (G n)‖^2) atTop (𝓝 (-2*inner ℝ u (lam•u-b))):=by
    have H:=((tendsto_const_nhds (x:=(-2:ℝ))).mul (hG1.inner hG2))
    convert H using 1
    funext n
    rw [←real_inner_self_eq_norm_sq]
    exact lineMarkedJump_pairSymmetric ρ hρ hρ1 S hS hsym p hp hpos L (by omega) hZ (G n) (G n)
  have hE':-2*inner ℝ u (lam•u-b)≤4*ε^2:=by unfold C at hE;linarith [mul_nonneg hlam.le (sq_nonneg ‖u‖)]
  have H1:∀ᶠn in atTop,‖B (F+P (G n))‖<d:=(tendsto_order.1 hLim).2 d (hm.trans_lt (by linarith))
  have H2:∀ᶠn in atTop,‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (G n)‖^2<4*ε^2+d:=(tendsto_order.1 hEn).2 _ (by linarith)
  obtain ⟨n,hn,h'n⟩:=(H1.and H2).exists
  exact ⟨G n,hn,h'n⟩
#print axioms lineSymmetricRate_positive
#print axioms lineSymmetricDual_approxCylinder
end
end ASEP1D
