import ASEP1DAmbientShiftTaylorDifference
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientShiftDifference_shortZero (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s r a t:NNReal) (hst:a≤t)
    (g h:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g)
    (hh:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) r) h) (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K)
    (hs:∀m:ℕ,∀F:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) F→Measurable F→∀C:ℝ,(∀η,|F η|≤C)→ ambientShiftDifference S ρ hρ hρ1 p hp s r g h F a=0)
    (hshort:ambientTaylorRate S p L*((t:ℝ)-(a:ℝ))≤1/2)
    (m:ℕ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport (ambientRadius L m) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    ambientShiftDifference S ρ hρ hρ1 p hp s r g h F t=0:=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hδ:0≤(t:ℝ)-(a:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have H:∀n:ℕ,|ambientShiftDifference S ρ hρ hρ1 p hp s r g h F t|≤2*K*C*(3:ℝ)^m*(3/4:ℝ)^n:=by
    intro n
    apply (ambientShiftDifference_taylorBound S hS ρ hρ hρ1 p hp hpos L hL hZ s r a g h hg hh K hK hgK hhK hs n m F hF hM C hC t hst).trans
    change 2*K*C*B^n*ambientTaylorCoeff m n*((t:ℝ)-(a:ℝ))^n≤_
    calc
      _=2*K*C*(ambientTaylorCoeff m n*(B*((t:ℝ)-(a:ℝ)))^n):=by rw [mul_pow];ring
      _≤2*K*C*(ambientTaylorCoeff m n*(1/2:ℝ)^n):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le hδ) hshort n) (ambientTaylorCoeff_nonneg m n)) (by positivity)
      _≤2*K*C*((3:ℝ)^m*(3/4:ℝ)^n):=mul_le_mul_of_nonneg_left (ambientTaylorCoeff_geometric_bound m n) (by positivity)
      _=_:=by ring
  have hlim:Tendsto (fun n:ℕ=>2*K*C*(3:ℝ)^m*(3/4:ℝ)^n) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2*K*C*(3:ℝ)^m)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(3/4:ℝ)) (by norm_num: (3/4:ℝ)<1))
  have hh:|ambientShiftDifference S ρ hρ hρ1 p hp s r g h F t|≤0:=by
    by_contra! h
    obtain ⟨n,hn⟩:=((tendsto_order.mp hlim).2 _ h).exists
    exact (not_lt_of_ge (H n)) hn
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
#print axioms ambientShiftDifference_shortZero
end
end ASEP1D
