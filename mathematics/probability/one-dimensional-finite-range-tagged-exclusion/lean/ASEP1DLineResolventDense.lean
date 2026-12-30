import ASEP1DLineResolventTaylorDefect
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineCylinder_supportRadius (L:ℤ) (hL:1≤L) (F:LineCylinderSpace):
    ∃k:ℕ,orderPhysicalSupport (ambientRadius L k) F.1:=by
  let R:=physicalCylinderRadius F
  have hR:0≤R:=(physicalCylinderRadius_spec F).1
  refine ⟨R.natAbs,physicalSupport_mono R _ ?_ _ (physicalCylinderRadius_spec F).2⟩
  unfold ambientRadius
  rw [show (R.natAbs:ℤ)=R by omega]
  nlinarith
theorem lineHilbertTaylor_shortExact (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam)
    (h:LineL2 ρ hρ hρ1)
    (hRec:∀F:LineCylinderSpace,inner ℝ h (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L (by omega) hZ F))=lam*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F))
    (t:NNReal) (hshort:ambientTaylorRate S p L*(t:ℝ)≤1/2) (F:LineCylinderSpace):
    inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))=
      Real.exp (lam*(t:ℝ))*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F):=by
  let K:=‖h‖*(1+Real.exp (lam*(t:ℝ)))
  let B:=ambientTaylorRate S p L
  obtain ⟨k,hF⟩:=lineCylinder_supportRadius L hL F
  obtain ⟨_,⟨C,hC⟩,_⟩:=F.2
  have hC0:0≤C:=(abs_nonneg (F.1 default)).trans (hC default)
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  let d:=inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))-Real.exp (lam*(t:ℝ))*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)
  have H:∀n:ℕ,|d|≤K*C*(3:ℝ)^k*(3/4:ℝ)^n:=by
    intro n
    have HA:=lineHilbertTaylorDefect m S hS ρ hρ hρ1 p hp hpos L hL hZ lam hlam h hRec t n k F hF C hC t le_rfl
    change |d|≤K*C*B^n*ambientTaylorCoeff k n*(t:ℝ)^n at HA
    apply HA.trans
    calc
      _=K*C*(ambientTaylorCoeff k n*(B*(t:ℝ))^n):=by rw [mul_pow];ring
      _≤K*C*(ambientTaylorCoeff k n*(1/2:ℝ)^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le t.2) hshort n) (ambientTaylorCoeff_nonneg k n)) (by unfold K;positivity)
      _≤K*C*((3:ℝ)^k*(3/4:ℝ)^n):=mul_le_mul_of_nonneg_left (ambientTaylorCoeff_geometric_bound k n) (by unfold K;positivity)
      _=_:=by ring
  have ht:Tendsto (fun n:ℕ=>K*C*(3:ℝ)^k*(3/4:ℝ)^n) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num:|(3/4:ℝ)|<1)).const_mul (K*C*(3:ℝ)^k)
  have hd:|d|≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall H)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))
def lineCylinderL2Core (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Submodule ℝ (LineL2 ρ hρ hρ1):=
  LinearMap.range (lineCylinderToLp ρ hρ hρ1)
theorem lineResolvent_orthogonalZero (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam)
    (h:LineL2 ρ hρ hρ1) (hh:h∈(lineCylinderL2Core ρ hρ hρ1).topologicalClosure)
    (hRec:∀F:LineCylinderSpace,inner ℝ h (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L (by omega) hZ F))=lam*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)):
    h=0:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  let t:NNReal:=⟨1/(2*B),by positivity⟩
  have ht:0<(t:ℝ):=by change 0<1/(2*B);positivity
  have hshort:B*(t:ℝ)≤1/2:=by change B*(1/(2*B))≤1/2;field_simp;linarith
  let P:=linePairOperator m S hS ρ hρ hρ1 p hp hpos t
  let q:=(innerSL ℝ h).comp P
  let r:LineL2 ρ hρ hρ1→L[ℝ]ℝ:=Real.exp (lam*(t:ℝ)) • innerSL ℝ h
  have hEq:∀f∈(lineCylinderL2Core ρ hρ hρ1),q f=r f:=by
    intro f hf
    obtain ⟨F,rfl⟩:=hf
    exact lineHilbertTaylor_shortExact m S hS ρ hρ hρ1 p hp hpos L hL hZ lam hlam h hRec t hshort F
  have he:q h=r h:=by
    have hc:IsClosed {f|q f=r f}:=isClosed_eq q.continuous r.continuous
    exact closure_minimal hEq hc hh
  change inner ℝ h (P h)=Real.exp (lam*(t:ℝ))*inner ℝ h h at he
  have H:=abs_real_inner_le_norm h (P h)
  have H2:=linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos t h
  rw [he,real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity)] at H
  have H3:=mul_le_mul_of_nonneg_left H2 (norm_nonneg h)
  have hExp:1<Real.exp (lam*(t:ℝ)):=Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  by_contra! hn
  have hn':0<‖h‖:=norm_pos_iff.mpr hn
  change ‖h‖ * ‖P h‖≤‖h‖ * ‖h‖ at H3
  have H4:=mul_lt_mul_of_pos_right hExp (sq_pos_of_pos hn')
  nlinarith
#print axioms lineCylinder_supportRadius
#print axioms lineHilbertTaylor_shortExact
#print axioms lineResolvent_orthogonalZero
end
end ASEP1D
