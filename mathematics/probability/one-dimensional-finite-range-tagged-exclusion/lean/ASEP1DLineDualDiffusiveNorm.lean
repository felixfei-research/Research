import ASEP1DRankDriftSymmetricApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineMarkedDual_diffusiveNorm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS0:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F:LineCylinderSpace) (ε:ℝ) (hε:0≤ε)
    (hDual:∀G:LineCylinderSpace,|inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)|≤ε*‖lineJumpVector true ρ hρ hρ1 S hS0 p L hZ G‖)
    (T:NNReal) (hT:0<T):
    ‖lineCylinderIntegralL2 true S ρ hρ hρ1 p hp F T‖≤(3*Real.sqrt (2*ε^2)+Real.sqrt (4*ε^2))*Real.sqrt (T:ℝ):=by
  let t:ℝ:=T
  have ht:0<t:=by exact_mod_cast hT
  let lam:=t⁻¹
  have hlam:0<lam:=inv_pos.mpr ht
  let b:=lineCylinderToLp ρ hρ hρ1 F
  let C:=2*ε^2
  obtain ⟨a,ha,he⟩:=lineTrueResolvent_exists true S hS0 ρ hρ hρ1 p hp hpos L hL hZ lam hlam b (Submodule.le_topologicalClosure _ ⟨F,rfl⟩)
  let u:=a.1
  have hEq:a.2=lam•u-b:=by change lam•u-a.2=b at he;rw [←he];abel
  have hu:(u,lam•u-b)∈(lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure:=by rw [←hEq];exact ha
  have hClosed: (inner ℝ b u)^2≤ ε^2*(-2*inner ℝ u (lam•u-b)):=by
    let J:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={x|(inner ℝ b x.1)^2≤ε^2*(-2*inner ℝ x.1 x.2)}
    have hJ:IsClosed J:=isClosed_le ((continuous_const.inner continuous_fst).pow 2) (continuous_const.mul (continuous_const.mul (continuous_fst.inner continuous_snd)))
    apply closure_minimal _ hJ hu
    intro x hx
    obtain ⟨G,rfl⟩:=hx
    change (inner ℝ b (lineCylinderToLp ρ hρ hρ1 G))^2≤ε^2*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 G) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L (by omega) hZ G)))
    rw [←lineJumpVector_normSq true ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ G,←mul_pow,←sq_abs (inner ℝ b _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hDual G) 2
  obtain ⟨j,G,hG,hj,hEn⟩:=lineJumpGraph_exists true ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ (u,lam•u-b) hu
  change ‖j‖^2= -2*inner ℝ u (lam•u-b) at hEn
  have hE:lam*‖u‖^2-inner ℝ u (lam•u-b)≤C:=by
    have H:inner ℝ b u=lam*‖u‖^2-inner ℝ u (lam•u-b):=by rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm b u];ring
    have hh:0≤lam*‖u‖^2:=by positivity
    have hE0:inner ℝ u (lam•u-b)≤0:=by nlinarith only [hEn,sq_nonneg ‖j‖]
    rw [H] at hClosed
    change _≤2*ε^2
    by_contra! hn
    have HP:0<lam*‖u‖^2-inner ℝ u (lam•u-b):=(by positivity:0≤2*ε^2).trans_lt hn
    have HM:=mul_pos HP (sub_pos.mpr hn)
    nlinarith only [hClosed,hh,hE0,HM,mul_nonneg (sq_nonneg ε) hh]
  have hlamu:0≤lam*‖u‖^2:=by positivity
  have hE0:inner ℝ u (lam•u-b)≤0:=by nlinarith only [hEn,sq_nonneg ‖j‖]
  have hC:0≤C:=by linarith
  have hU:‖u‖≤Real.sqrt C*Real.sqrt t:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC,Real.sq_sqrt ht.le]
    have H:lam*‖u‖^2≤C:=by linarith
    have hh:‖u‖^2/t≤C:=by simpa [lam,div_eq_mul_inv,mul_comm] using H
    exact (div_le_iff₀ ht).mp hh
  have hjB:‖j‖≤Real.sqrt (2*C):=by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith
  obtain ⟨K,I,hK,hI,hIF,hEI⟩:=lineGraphEndpoint_boundedFactorizationExact true S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ T
  let P:=lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos T
  let Q:=lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos 0
  have E:P u-Q u=K j+I (lam•u-b):=hEI G u _ j hG hj
  have E':I b=K j+lam•I u-(P u-Q u):=by
    rw [map_sub,map_smul] at E
    rw [E]
    abel
  have hIu:‖lam•I u‖≤‖u‖:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hlam]
    refine (mul_le_mul_of_nonneg_left (hI u) hlam.le).trans ?_
    change lam*(t*‖u‖)≤_
    rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  have hPQ:‖P u-Q u‖≤2*‖u‖:=by
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    ring_nf
    exact le_rfl
  rw [←hIF F]
  change ‖I b‖≤_
  rw [E']
  calc
    _≤‖K j+lam•I u‖+‖P u-Q u‖:=norm_sub_le _ _
    _≤(‖K j‖+‖lam•I u‖)+2*‖u‖:=add_le_add (norm_add_le _ _) hPQ
    _≤(Real.sqrt t*Real.sqrt (2*C)+‖u‖)+2*‖u‖:=add_le_add_right (add_le_add ((hK j).trans (mul_le_mul_of_nonneg_left hjB (Real.sqrt_nonneg _))) hIu) _
    _≤(Real.sqrt t*Real.sqrt (2*C)+Real.sqrt C*Real.sqrt t)+2*(Real.sqrt C*Real.sqrt t):=add_le_add (add_le_add_left hU _) (mul_le_mul_of_nonneg_left hU (by norm_num))
    _=_:=by
      rw [show 2*C=4*ε^2 by unfold C;ring]
      unfold t C
      ring
#print axioms lineMarkedDual_diffusiveNorm
end
end ASEP1D
