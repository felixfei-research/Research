import ASEPActualPhysicalHighBandGap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualOnePinHighLog (n:ℕ) (hn:0<n) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (δ:ℝ) (hδ:0<δ) (hE:complexExchangeEnergy n g≠⊤)
    (hband:∀ᵐ z:UnitTorus2 ∂volume,physicalMomentumRadius z<δ→
      actualFiberMass n (actualReferenceFiberOfSpectrum n hn g hg z)=0) (x:Site):
    (∑' B:Finset Site,if B.card=n∧x∈B then ENNReal.ofReal (‖g B‖^2) else 0)≤
      ENNReal.ofReal (40*Real.log (2+(n:ℝ)/δ))*complexExchangeEnergy n g:=by
  classical
  let M:=homogeneousSqMass n g
  let E:=complexExchangeEnergy n g
  let r:=fun x=>‖actualOnePinVec n g hg x‖
  let lam:=δ^2/(n:ℝ)^2
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hlam:0<lam:=by unfold lam;positivity
  have hgap:=actualHighBandMass n hn g hg δ hδ hband
  change ENNReal.ofReal (δ^2)*M≤(8*(n:ℝ≥0∞))*E at hgap
  have hM:M≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold M homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hm:scalarSquareMass r=(n:ℝ≥0∞)*M:=actualOnePinMarginalMass n g hg
  have he:scalarDirectedEnergy r≤E:=actualOnePinMarginalEnergy n g hg
  have hfin:scalarSquareMass r≠⊤:=by rw [hm];exact ENNReal.mul_ne_top (by finiteness) hM
  have hmass: (ENNReal.ofReal lam)*((n:ℝ≥0∞)*M)≤8*E:=by
    have hR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hE) hgap
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hR
    have hh:lam*(n:ℝ)*M.toReal≤8*E.toReal:=by
      apply (mul_le_mul_right hnR).mp
      have hL:lam*(n:ℝ)*M.toReal*(n:ℝ)=δ^2*M.toReal:=by unfold lam;field_simp
      rw [hL]
      nlinarith
    have hE':E≠⊤:=hE
    rw [←ENNReal.ofReal_toReal hM,←ENNReal.ofReal_toReal hE',←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity:0≤(n:ℝ)),←ENNReal.ofReal_mul hlam.le,←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    simpa [mul_assoc] using hh
  have htrace:=actualScalarWeightedLogTrace lam hlam r (fun _=>norm_nonneg _) hfin x
  rw [hm,←ENNReal.ofReal_pow (norm_nonneg _) 2,actualOnePinNorm n g hg x] at htrace
  have hL:greenLogFactor lam≤4*Real.log (2+(n:ℝ)/δ):=greenLogFactor_ratio _ _ hnR hδ
  have hp:0≤Real.log (2+(n:ℝ)/δ):=by
    apply Real.log_nonneg
    have h:0≤(n:ℝ)/δ:=by positivity
    linarith
  apply htrace.trans
  calc
    _ ≤ ENNReal.ofReal (4*Real.log (2+(n:ℝ)/δ))*(8*E+2*E):=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hL) (add_le_add hmass (mul_le_mul_left' he 2))
    _ = _ :=by
      rw [←add_mul,show (8:ℝ≥0∞)+2=10 by norm_num,←mul_assoc,←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by positivity)]
      congr 2;ring

#print axioms actualOnePinHighLog
end
end ASEPTwoPin
