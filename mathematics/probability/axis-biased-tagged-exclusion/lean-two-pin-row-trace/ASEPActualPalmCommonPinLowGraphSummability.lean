import ASEPActualPalmCommonPinPlateauAlgebra
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCommonLowGraphSummability (lam T q α ρ c γ D:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hD:0<D)
    (v:Fin 2→ℝ) (u:ℕ→GlobalCloudL2) (r:ℕ→ℝ)
    (hr:∀n,0≤r n) (hR:∀n,r n≤D*ballisticDegreeRadius c γ n):
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (r (k+1)) (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (r (k+1)) hlam (ht (k+1)) v (u (k+1))
    (∑'k:ℕ,A k)≠⊤→(∑'k:ℕ,Z k)≠⊤→
      (∑'k:ℕ,actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1))))≠⊤:=by
  intro x t w ht A Z hA hZ
  let β:=1-α
  have hβ:0<β:=by unfold β;linarith
  let s:=driftSpeed ρ v
  have hs:0≤s:=driftSpeed_nonneg _ _
  let L:=fun n:ℕ=>ENNReal.ofReal (ballisticLowCoeff β c γ (q+2) s T n)
  have hL:(∑'n:ℕ,L n)≠⊤:=ballisticLowCoeff_tsum β c γ (q+2) s T hβ hc hγ hs (by linarith)
  let K:=ENNReal.ofReal (9216000*D^(β/2))
  have hK:K≠⊤:=ENNReal.ofReal_ne_top
  have hpoint (k:ℕ):actualCommonLowParentWeight (k+1)*
      actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1)))≤
        K*L (k+1)*(A k)^(1/2:ℝ)*(Z k)^(1/2:ℝ):=by
    let n:=k+1
    have hx:0<x n:=by unfold x;positivity
    have hw:0<w n:=Real.rpow_pos_of_pos hx _
    have H:=actualCommonLowRadiusBallistic n (by omega) lam (t n) (w n) α (r n) ρ hlam (ht n) hw hα hα1 (hr n) v (u n)
    let B:=Real.sqrt (t n)/w n*(s^β*(r n)^(β/2)*lowDriftLogConstant β (n+1))
    change actualCommonLowRadiusMass n (by omega) (r n) ρ v (u n) (actualReferenceVecL2 (u n))≤
      ENNReal.ofReal B*(A k)^(1/2:ℝ)*(Z k)^(1/2:ℝ) at H
    have hb:0≤B:=by
      have hr0:=hr n
      unfold B lowDriftLogConstant
      positivity
    have hxcast:((n+1:ℕ):ℝ)=x n:=by unfold x;push_cast;ring
    have hc1:actualCommonLowParentWeight n*ENNReal.ofReal B≤K*L n:=by
      unfold actualCommonLowParentWeight K L
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (by positivity),
        ←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [hxcast]
      unfold B w t ballisticLowCoeff
      rw [Real.rpow_neg hx.le,div_inv_eq_mul]
      have hrpow:(r n)^(β/2)≤D^(β/2)*(ballisticDegreeRadius c γ n)^(β/2):=by
        have hh:=Real.rpow_le_rpow (hr n) (hR n) (by linarith:0≤β/2)
        rwa [Real.mul_rpow hD.le (ballisticDegreeRadius_pos c γ n).le] at hh
      have hp:x n^q*x n^2=x n^(q+2):=by rw [←Real.rpow_natCast,←Real.rpow_add hx];norm_num
      change 9216000*(x n)^2*(Real.sqrt (T*x n)*(x n)^q*(s^β*(r n)^(β/2)*lowDriftLogConstant β (n+1)))≤
        9216000*D^(β/2)*((x n)^(q+2)*Real.sqrt (T*x n)*s^β*(ballisticDegreeRadius c γ n)^(β/2)*lowDriftLogConstant β (n+1))
      calc
        _≤9216000*(x n)^2*(Real.sqrt (T*x n)*(x n)^q*(s^β*(D^(β/2)*(ballisticDegreeRadius c γ n)^(β/2))*lowDriftLogConstant β (n+1))):=by
          unfold lowDriftLogConstant;gcongr
        _=_:=by rw [←hp];ring
    apply (mul_le_mul_left' H _).trans
    calc
      _=actualCommonLowParentWeight n*ENNReal.ofReal B*(A k)^(1/2:ℝ)*(Z k)^(1/2:ℝ):=by ring
      _≤_:=mul_le_mul_right' (mul_le_mul_right' hc1 _) _
  have hfin:(∑'k:ℕ,L (k+1))≠⊤:=ne_top_of_le_ne_top hL (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective L)
  have hBound:(∑'k:ℕ,actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1))))≤
      K*(∑'k:ℕ,L (k+1))*(∑'k:ℕ,A k)^(1/2:ℝ)*(∑'k:ℕ,Z k)^(1/2:ℝ):=by
    apply (ENNReal.tsum_le_tsum hpoint).trans
    calc
      _≤∑'k:ℕ,K*L (k+1)*(∑'k:ℕ,A k)^(1/2:ℝ)*(∑'k:ℕ,Z k)^(1/2:ℝ):=by
        apply ENNReal.tsum_le_tsum;intro k
        exact mul_le_mul' (mul_le_mul_left' (ENNReal.rpow_le_rpow (ENNReal.le_tsum k) (by norm_num:0≤(1/2:ℝ))) _)
          (ENNReal.rpow_le_rpow (ENNReal.le_tsum k) (by norm_num:0≤(1/2:ℝ)))
      _=_:=by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  exact ne_top_of_le_ne_top (by finiteness) hBound

#print axioms actualCommonLowGraphSummability
end
end ASEPTwoPin
