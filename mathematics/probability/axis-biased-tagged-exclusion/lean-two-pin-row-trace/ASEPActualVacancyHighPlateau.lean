import ASEPActualVacancyHighAdjacentBlock
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualVacancyHighPlateauCoeff (ρ:ℝ) (c:ℕ→ℂ) (m:ℕ):ℂ:=
  -(Real.sqrt (ρ*(1-ρ)):ℂ)*(c m-c (m+1))

theorem actualVacancyHighPlateauCoeffBound (ρ A R:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hA:0≤A) (hR:0<R)
    (c:ℕ→ℂ) (hc:∀ m,‖c m-c (m+1)‖≤A/(R*((m:ℝ)+1))) (m:ℕ):
    ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c m‖^2)*((m+1:ℕ):ℝ≥0∞)≤ENNReal.ofReal ((A/R)^2):=by
  let x:ℝ:=(m:ℝ)+1
  have hx:1≤x:=by dsimp [x];linarith [show 0≤(m:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hsq:Real.sqrt (ρ*(1-ρ))≤1:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num:0≤(1:ℝ))).1
    rw [Real.sq_sqrt (mul_nonneg hρ (by linarith))]
    nlinarith [sq_nonneg (ρ-1/2)]
  have hnorm:‖actualVacancyHighPlateauCoeff ρ c m‖≤(A/R)/x:=by
    unfold actualVacancyHighPlateauCoeff
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _≤1*‖c m-c (m+1)‖:=mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _≤_:=by rw [one_mul,div_div];exact hc m
  have hreal:‖actualVacancyHighPlateauCoeff ρ c m‖^2*x≤(A/R)^2:=by
    have hnx:‖actualVacancyHighPlateauCoeff ρ c m‖*x≤A/R:=(le_div_iff₀ hx0).1 hnorm
    have hq:= (sq_le_sq₀ (by positivity:0≤‖actualVacancyHighPlateauCoeff ρ c m‖*x) (by positivity:0≤A/R)).2 hnx
    have he:‖actualVacancyHighPlateauCoeff ρ c m‖^2*x≤(‖actualVacancyHighPlateauCoeff ρ c m‖*x)^2:=by
      nlinarith [mul_nonneg (sq_nonneg ‖actualVacancyHighPlateauCoeff ρ c m‖) (show 0≤x^2-x by nlinarith)]
    exact he.trans hq
  have he:ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c m‖^2*x)=ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c m‖^2)*((m+1:ℕ):ℝ≥0∞):=by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold x
    push_cast
    rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  rw [←he]
  exact ENNReal.ofReal_le_ofReal hreal

theorem actualVacancyHighPlateauRaiseBound (ρ A R:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hA:0≤A) (hR:0<R)
    (c:ℕ→ℂ) (hc:∀ m,‖c m-c (m+1)‖≤A/(R*((m:ℝ)+1)))
    (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):
    homogeneousSqMass (m+1) (fun B=>actualVacancyHighPlateauCoeff ρ c m*actualHighDegreeOutput (m+1) (r (m+1))
      (actualPinCreation a (actualHighTaggedOutput r j u hu m))
      (actualPinCreation_l2 a _ (actualHighTaggedOutput_l2 r j u hu m)) B)≤
      64*ENNReal.ofReal ((A/R)^2)*complexExchangeEnergy m (u m):=by
  apply (actualHighVacancyAdjacentRaiseMass r j a u hu m _).trans
  have hh:ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c m‖^2)*(m:ℝ≥0∞)≤ENNReal.ofReal ((A/R)^2):=by
    apply le_trans _ (actualVacancyHighPlateauCoeffBound ρ A R hρ hρ1 hA hR c hc m)
    gcongr
    exact_mod_cast (show m≤m+1 by omega)
  rw [mul_assoc (64:ℝ≥0∞)]
  exact mul_le_mul_right' (mul_le_mul_left' hh 64) _

theorem actualVacancyHighPlateauLowerBound (ρ A R:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hA:0≤A) (hR:0<R)
    (c:ℕ→ℂ) (hc:∀ m,‖c m-c (m+1)‖≤A/(R*((m:ℝ)+1)))
    (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):
    homogeneousSqMass m (fun B=>(-actualVacancyHighPlateauCoeff ρ c m)*actualHighDegreeOutput m (r m)
      (pinSlice a (actualHighTaggedOutput r j u hu (m+1)))
      (pinSlice_l2 _ a (actualHighTaggedOutput_l2 r j u hu (m+1))) B)≤
      64*ENNReal.ofReal ((A/R)^2)*complexExchangeEnergy (m+1) (u (m+1)):=by
  apply (actualHighVacancyAdjacentLowerMass r j a u hu m _).trans
  rw [norm_neg,mul_assoc (64:ℝ≥0∞)]
  exact mul_le_mul_right' (mul_le_mul_left' (actualVacancyHighPlateauCoeffBound ρ A R hρ hρ1 hA hR c hc m) 64) _

#print axioms actualVacancyHighPlateauCoeffBound
#print axioms actualVacancyHighPlateauRaiseBound
#print axioms actualVacancyHighPlateauLowerBound
end
end ASEPTwoPin
