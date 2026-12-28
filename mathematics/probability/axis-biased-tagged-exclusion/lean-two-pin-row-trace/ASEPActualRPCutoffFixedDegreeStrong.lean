import ASEPActualRPCutoffLowBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualRPCutoffFixedDegreeStrong (n:ℕ) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠n→g B=0) (hE:complexExchangeEnergy n g≠⊤):
    Tendsto (fun i=>|(actualRPFormL2 (actualDegreeBoundedCutoff n (p i) (hp i) (hb i) g hg) g).re|) atTop (𝓝 0):=by
  by_cases hn:0<n
  · let F:=fun i=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg
    let hF:=fun i=>actualPhysicalBoundedMultiplierL2 n hn (p i) (hp i) (hb i) g hg
    let H:=fun i B=>F i B-g B
    let hH:=fun i=>actualL2_sub (F i) g (hF i) hg
    have hHc:∀i B,B.card≠n→H i B=0:=by
      intro i B h
      unfold H F
      rw [actualPhysicalBoundedMultiplier_homogeneous _ _ _ _ _ _ _ _ h,hcard B h,sub_self]
    let E:=complexExchangeEnergy n g
    let M:ℝ≥0∞:=(24+9*(4608:ℝ≥0∞)^2)*(n:ℝ≥0∞)^2*E
    have hM:M≠⊤:=by unfold M E;finiteness
    have hD:Tendsto (fun i=>complexExchangeEnergy n (H i)) atTop (𝓝 0):=actualPhysicalBoundedMultiplierEnergyStrong n hn p hp hb hlim g hg hE
    have hupper:Tendsto (fun i=>M*complexExchangeEnergy n (H i)) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul (a:=M) (b:=0) tendsto_const_nhds (Or.inr (by simp)) hD (Or.inr hM)
    have hz:Tendsto (fun i=>ENNReal.ofReal (|(actualRPFormL2 (F i) g).re|^2)) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _=>zero_le _)
      intro i
      have he:(actualRPFormL2 (F i) g).re=(actualRPFormL2 (H i) g).re:=by
        unfold H;rw [actualRPForm_sub_left _ _ _ (hF i) hg hg,Complex.sub_re,actualRPForm_diagonal_re_zero,sub_zero]
      dsimp only
      rw [he]
      apply (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (Complex.abs_re_le_norm _))).trans
      exact actualUnrestrictedRPBothL2 n hn (H i) g (hH i) hg (hHc i) hcard
    have hreal:Tendsto (fun i=>|(actualRPFormL2 (F i) g).re|^2) atTop (𝓝 0):=by
      simpa [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _)] using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hz
    have hroot: Tendsto (fun i=>Real.sqrt (|(actualRPFormL2 (F i) g).re|^2)) atTop (𝓝 (Real.sqrt 0)):=Real.continuous_sqrt.continuousAt.tendsto.comp hreal
    simpa [actualDegreeBoundedCutoff,hn,F,Real.sqrt_sq_eq_abs] using hroot
  · simp [actualDegreeBoundedCutoff,hn,actualRPForm_diagonal_re_zero]

#print axioms actualRPCutoffFixedDegreeStrong
end
end ASEPTwoPin
