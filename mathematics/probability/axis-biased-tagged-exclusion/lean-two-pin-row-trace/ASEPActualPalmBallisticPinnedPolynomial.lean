import ASEPActualPalmBallisticPinnedUnrestricted
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualUnrestrictedHalfShiftPolynomial (m:ℕ) (f:Finset Site→ℂ):
    unrestrictedHalfShiftBound m f≤(4792320000:ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)^4*complexExchangeEnergy (m+1) f:=by
  let x:ℝ:=((m+2:ℕ):ℝ)
  let L:=Real.log (2+((m+1:ℕ):ℝ))
  have hx:0≤x:=by unfold x;positivity
  have hL:0≤L:=by unfold L;apply Real.log_nonneg; norm_cast;omega
  have hL2:L^2≤4*x^2:=by
    have h1:L≤2*x:=by
      have h:=Real.log_le_sub_one_of_pos (show 0<2+((m+1:ℕ):ℝ) by positivity)
      unfold L x;push_cast at h ⊢;linarith [show 0≤(m:ℝ) by positivity]
    nlinarith [(sq_le_sq₀ hL (by positivity:0≤2*x)).mpr h1]
  have hM:((m+1:ℕ):ℝ≥0∞)≤((m+2:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.le_succ (m+1)
  have hlog:ENNReal.ofReal (33280*L^2)≤(133120:ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)^2:=by
    have hc:(133120:ℝ≥0∞)=ENNReal.ofReal 133120:=by norm_num
    rw [hc,←(show ENNReal.ofReal x=((m+2:ℕ):ℝ≥0∞) by unfold x; exact ENNReal.ofReal_natCast _),←ENNReal.ofReal_pow hx,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  unfold unrestrictedHalfShiftBound
  change ((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (33280*L^2)*(36000*((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+1) f)≤_
  calc
    _≤((m+2:ℕ):ℝ≥0∞)*((133120:ℝ≥0∞)*((m+2:ℕ):ℝ≥0∞)^2)*(36000*((m+2:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+1) f):=
      mul_le_mul' (mul_le_mul' hM hlog) (mul_le_mul_right' (mul_le_mul_left' hM _) _)
    _=_:=by ring

theorem actualPinnedOrdinaryPolynomialPair (m:ℕ) (j:Fin 2) (a b:Site) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0)
    (p:Fin 2→ℤ) (hp:p=Pi.single j 1∨p= -(Pi.single j 1)):
    ENNReal.ofReal (‖actualAnchoredOrdinaryPair p a b u v‖^2)≤
      4*(4792320000:ℝ≥0∞)^2*((m+2:ℕ):ℝ≥0∞)^8*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v:=by
  apply (actualAnchoredOrdinaryUnrestrictedPair m j a b u v hU hV p hp).trans
  apply (mul_le_mul' (mul_le_mul_left' (actualUnrestrictedHalfShiftPolynomial m u) _) (actualUnrestrictedHalfShiftPolynomial m v)).trans_eq
  ring

theorem actualPinnedConveyorPolynomialPair (rev:Bool) (m:ℕ) (a b:Site) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualVerticalPinnedConveyorPair rev a b u v‖^2)≤
      1544*((m+2:ℕ):ℝ≥0∞)^8*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v:=by
  apply (actualVerticalPinnedConveyorUnrestricted rev m a b u v hU hV).trans
  let x:ℝ≥0∞:=((m+2:ℕ):ℝ≥0∞)
  have hm:(m:ℝ≥0∞)≤x:=by unfold x;exact_mod_cast (show m≤m+2 by omega)
  have hx:1≤x:=by unfold x;exact_mod_cast (show 1≤m+2 by omega)
  have h1:1+192*(m:ℝ≥0∞)≤193*x:=by
    calc
      _≤x+192*x:=add_le_add hx (mul_le_mul_left' hm _)
      _=_:=by ring
  have hpoly:8*(m:ℝ≥0∞)^2*(1+192*(m:ℝ≥0∞))≤1544*x^8:=by
    calc
      _≤8*x^2*(193*x):=mul_le_mul' (mul_le_mul_left' (pow_le_pow_left' hm 2) _) h1
      _=1544*x^3:=by ring
      _≤_:=mul_le_mul_left' (pow_le_pow_right' hx (by omega:3≤8)) _
  exact mul_le_mul_right' (mul_le_mul_right' hpoly _) _

#print axioms actualUnrestrictedHalfShiftPolynomial
#print axioms actualPinnedOrdinaryPolynomialPair
#print axioms actualPinnedConveyorPolynomialPair
end
end ASEPTwoPin
