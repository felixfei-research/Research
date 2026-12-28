import ASEPActualTaggedLowerUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualVacancyDiskAreaCoefficient (γ c:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c):
    ∃ M:ℝ≥0∞,M≠⊤ ∧ ∀ n m:ℕ, m≤n→
      (n:ℝ≥0∞)*volume (actualMomentumBall (actualVacancyCutoffDelta γ c n))*(4*(m:ℝ≥0∞))≤M:=by
  obtain ⟨K,hK,h⟩:=actualVacancyCutoffUniformCoefficients γ c hγ hγ1 hc
  refine ⟨ENNReal.ofReal (4*K),ENNReal.ofReal_ne_top,?_⟩
  intro n m hm
  let δ:=actualVacancyCutoffDelta γ c n
  have hd:0<δ:=actualVacancyCutoffDelta_pos _ _ _
  have hd1:δ≤1:=actualVacancyCutoffDelta_le_one _ _ hc.le _
  have hδπ:δ<Real.pi:=by linarith [Real.two_le_pi]
  have ha:volume (actualMomentumBall δ)≤ENNReal.ofReal (δ^2):=by
    apply (actualBall_area_bound δ hd.le hδπ).trans
    rw [←ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh:δ/Real.pi≤δ:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
    exact (sq_le_sq₀ (by positivity) hd.le).2 hh
  have hn:=h n
  change _ ∧ ((n:ℝ)+1)^2*δ^2≤K ∧ _ at hn
  have hreal:4*(n:ℝ)*δ^2*(m:ℝ)≤4*K:=by
    have hmn:(m:ℝ)≤n:=by exact_mod_cast hm
    have hnn:0≤(n:ℝ):=by positivity
    have hh:(n:ℝ)*(m:ℝ)≤((n:ℝ)+1)^2:=by
      calc
        _≤(n:ℝ)*n:=mul_le_mul_of_nonneg_left hmn hnn
        _≤_:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg δ),hn.2.1]
  apply (mul_le_mul_right' (mul_le_mul_left' ha (n:ℝ≥0∞)) (4*(m:ℝ≥0∞))).trans
  have he:ENNReal.ofReal (4*(n:ℝ)*δ^2*(m:ℝ))=(n:ℝ≥0∞)*ENNReal.ofReal (δ^2)*(4*(m:ℝ≥0∞)):=by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
    ring
  rw [←he]
  exact ENNReal.ofReal_le_ofReal hreal

theorem actualVacancyRaiseNumberUniform (γ c:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c):
    ∃ M:ℝ≥0∞,M≠⊤ ∧ ∀ (j:TaggedShiftKind) (a:Site) (n:ℕ) (hn:0<n)
      (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),
      let δ:=actualVacancyCutoffDelta γ c n
      let F:=actualTaggedDifference j f
      let hF:=actualTaggedDifference_l2 j f hf
      let G:=actualTaggedDifference j g
      let hG:=actualTaggedDifference_l2 j g hg
      actualDegreeLowMass n hn δ (actualPinCreation a F) (actualPinCreation_l2 a F hF)≤M*complexExchangeEnergy (n-1) f ∧
      actualDegreeLowMass n hn δ (actualPinCreation a (pinSlice a G)) (actualPinCreation_l2 a _ (pinSlice_l2 G a hG))≤M*complexExchangeEnergy n g:=by
  obtain ⟨M,hM,h⟩:=actualVacancyDiskAreaCoefficient γ c hγ hγ1 hc
  refine ⟨M,hM,?_⟩
  intro j a n hn f g hf hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  intro δ F hF G hG
  constructor
  · have h1:=actualLowPinCreation k a δ F hF
    apply h1.trans
    apply (mul_le_mul_left' (actualTaggedDifferenceEnergy j k f) _).trans
    rw [←mul_assoc]
    exact mul_le_mul_right' (h (k+1) k (by omega)) _
  · apply (actualLowNumberProjection (k+1) hn a δ G hG).trans
    apply (mul_le_mul_left' (actualTaggedDifferenceEnergy j (k+1) g) _).trans
    rw [←mul_assoc]
    exact mul_le_mul_right' (h (k+1) (k+1) le_rfl) _

#print axioms actualVacancyDiskAreaCoefficient
#print axioms actualVacancyRaiseNumberUniform
end
end ASEPTwoPin
