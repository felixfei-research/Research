import ASEPActualPhysicalHighProjection
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualHighProjectionEnergyBound (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    complexExchangeEnergy n (actualPhysicalHighProjection n hn δ g hg)≤4*complexExchangeEnergy n g:=by
  classical
  let p:=actualPhysicalBallProjection n hn δ g hg
  have h (e:MarkedEdge):fullMarkedMass n (actualPhysicalHighProjection n hn δ g hg) e≤
      2*(fullMarkedMass n g e+fullMarkedMass n p e):=by
    unfold fullMarkedMass markedNorm actualPhysicalHighProjection
    by_cases he:neighbor e.1.1 e.1.2∧e.2.card=n
    · rw [if_pos he,if_pos he,if_pos he]
      let a:=g e.2-g (swapSet e.1.1 e.1.2 e.2)
      let b:=p e.2-p (swapSet e.1.1 e.1.2 e.2)
      have hh:actualPhysicalHighProjection n hn δ g hg e.2-actualPhysicalHighProjection n hn δ g hg (swapSet e.1.1 e.1.2 e.2)=a-b:=by
        unfold actualPhysicalHighProjection a b p;ring
      change ENNReal.ofReal (‖actualPhysicalHighProjection n hn δ g hg e.2-actualPhysicalHighProjection n hn δ g hg (swapSet e.1.1 e.1.2 e.2)‖^2)≤2*(ENNReal.ofReal (‖a‖^2)+ENNReal.ofReal (‖b‖^2))
      rw [hh,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hs:‖a-b‖^2≤(‖a‖+‖b‖)^2:=(sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 (norm_sub_le a b)
      nlinarith [sq_nonneg (‖a‖-‖b‖)]
    · simp [he]
  change (∑' e,fullMarkedMass n (actualPhysicalHighProjection n hn δ g hg) e)≤4*(∑' e,fullMarkedMass n g e)
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  have hp:(∑' e,fullMarkedMass n p e)≤∑' e,fullMarkedMass n g e:=actualPhysicalBallEnergyContraction n hn δ g hg
  exact (mul_le_mul_left' (add_le_add_left hp _) 2).trans (by rw [←two_mul,←mul_assoc];norm_num)

theorem actualHighProjectionOnePinLog (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (δ:ℝ) (hδ:0<δ) (hE:complexExchangeEnergy n g≠⊤) (x:Site):
    (∑' B:Finset Site,if B.card=n∧x∈B then ENNReal.ofReal (‖actualPhysicalHighProjection n hn δ g hg B‖^2) else 0)≤
      ENNReal.ofReal (160*Real.log (2+(n:ℝ)/δ))*complexExchangeEnergy n g:=by
  classical
  let p:=actualPhysicalHighProjection n hn δ g hg
  have hp:complexExchangeEnergy n p≤4*complexExchangeEnergy n g:=actualHighProjectionEnergyBound n hn δ g hg
  have hpf:complexExchangeEnergy n p≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hE) hp
  have h:=actualOnePinHighFourierLog n hn p (actualPhysicalHighProjectionL2 n hn δ g hg) δ hδ hpf
    (actualPhysicalHighProjection_support n hn δ g hg) x
  have hh:0≤Real.log (2+(n:ℝ)/δ):=by
    apply Real.log_nonneg
    have hnn:0≤(n:ℝ)/δ:=by positivity
    linarith
  apply h.trans
  calc
    _≤ENNReal.ofReal (40*Real.log (2+(n:ℝ)/δ))*(4*complexExchangeEnergy n g):=mul_le_mul_left' hp _
    _=_:=by
      rw [←mul_assoc,←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by positivity)]
      congr 2;ring
#print axioms actualHighProjectionOnePinLog
end
end ASEPTwoPin
