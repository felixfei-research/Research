import ASEP1DGenericVolterraMass
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem linePairTimeIntegral_bound (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h f:LineL2 ρ hρ hρ1) (T:NNReal):
    |linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos h T f|≤‖h‖*((T:ℝ)*‖f‖):=by
  rw [linePairTimeIntegral_apply,←Real.norm_eq_abs]
  have B:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=‖h‖*‖f‖)
    (f:=fun v=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos v.toNNReal f)) (fun v hv=>by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos v.toNNReal _) (norm_nonneg _)))
  rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] at B
  convert B using 1 <;> ring
theorem lineResolvent_massEstimate (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (b u:LineL2 ρ hρ hρ1) (lam:ℝ) (hlam:0<lam)
    (hu:(u,lam•u-b)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (N:NNReal) (ε:ℝ) (hε:0≤ε)
    (hB:∀t:NNReal,N≤t→∀g:LineL2 ρ hρ hρ1,|linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos g t b|≤‖g‖*(ε*Real.sqrt (t:ℝ))):
    ‖u‖≤6*((N:ℝ)*‖b‖+ε*Real.sqrt ((2*lam)⁻¹)):=by
  let T:ℝ:=(2*lam)⁻¹
  have hT:0<T:=inv_pos.mpr (by positivity)
  have hLam:lam*T=1/2:=by unfold T;field_simp
  let P:=linePairOperator m S hS ρ hρ hρ1 p hp hpos
  let f:=fun t:ℝ=>inner ℝ u (P t.toNNReal u)
  let B:=fun t:ℝ=>linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos u t.toNNReal b
  let M:=‖u‖*((N:ℝ)*‖b‖+ε*Real.sqrt T)
  have hF:0≤‖u‖^2:=sq_nonneg _
  have hM:0≤M:=by unfold M;positivity
  have hf(t:ℝ):|f t|≤‖u‖^2:=(abs_real_inner_le_norm _ _).trans (by rw [pow_two];exact mul_le_mul_of_nonneg_left (linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos t.toNNReal _) (norm_nonneg _))
  have hBm(t:ℝ)(ht:t∈Icc 0 T):|B t|≤M:=by
    have he:(t.toNNReal:ℝ)=t:=Real.coe_toNNReal t ht.1
    by_cases hn:N≤t.toNNReal
    · have H:=hB t.toNNReal hn u
      change _≤‖u‖*(ε*Real.sqrt (t.toNNReal:ℝ)) at H
      rw [he] at H
      exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity:(0:ℝ)≤(N:ℝ)*‖b‖) |>.trans' (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hε)) (norm_nonneg _))
    · have H:=linePairTimeIntegral_bound m S hS ρ hρ hρ1 p hp hpos u b t.toNNReal
      have Hn:(t.toNNReal:ℝ)≤(N:ℝ):=by exact_mod_cast le_of_not_ge hn
      exact H.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right Hn (norm_nonneg _)).trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _))
  have hI(t:ℝ)(ht:0≤t):IntervalIntegrable f volume 0 t:=by
    have H:=linePairOperator_timeIntervalIntegrable m S hS ρ hρ hρ1 p hp hpos u u t.toNNReal
    rwa [Real.coe_toNNReal t ht] at H
  have hE(t:ℝ)(ht:t∈Icc 0 T):f t=‖u‖^2-B t+lam*(∫s in 0..t,f s):=by
    have H:=linePairOperator_closedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ u u (lam•u-b) hu t.toNNReal
    rw [Real.coe_toNNReal t ht.1,real_inner_self_eq_norm_sq] at H
    have E:inner ℝ u (P t.toNNReal u)-‖u‖^2=linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos u t.toNNReal (lam•u-b):=by
      rw [linePairTimeIntegral_apply,Real.coe_toNNReal t ht.1];exact H
    rw [map_sub,map_smul,smul_eq_mul,linePairTimeIntegral_apply m S hS ρ hρ hρ1 p hp hpos u u,Real.coe_toNNReal t ht.1] at E
    change f t-‖u‖^2=lam*(∫s in 0..t,f s)-B t at E
    linarith
  have H:=boundedVolterra_massEstimate f B (‖u‖^2) M lam T hF hM hlam hT.le hLam hf hBm hI hE
  by_cases h:‖u‖=0
  · rw [h];positivity
  · have hu0:0<‖u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    unfold M at H
    apply le_of_not_gt
    intro hBad
    have hh:=mul_pos hu0 (sub_pos.mpr hBad)
    change 0<‖u‖*(‖u‖-6*((N:ℝ)*‖b‖+ε*Real.sqrt T)) at hh
    nlinarith only [H,hh]
#print axioms linePairTimeIntegral_bound
#print axioms lineResolvent_massEstimate
end
end ASEP1D
