import ASEPActualWeightedBallisticDegreeSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2500000

def actualDegreeDriftLogMass (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:FiberPairLp):ℝ≥0∞:=
  ∫⁻ z:FreeTupleTorus n,ENNReal.ofReal ((parentDriftMultiplier ρ v z)^2*(parentRadiusLog z)^2*
    ‖freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u)) z‖^2)

def actualDegreeBallisticA (n:ℕ) (hn:0<n) (lam δ:ℝ) (u:FiberPairLp):ℝ≥0∞:=
  ∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤δ},
    ENNReal.ofReal (actualReferenceFiberPaperEnergy n lam (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z))

def actualDegreeBallisticZ (n:ℕ) (hn:0<n) (lam t w α ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (v:Fin 2→ℝ) (u:FiberPairLp):ℝ≥0∞:=
  let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
  ∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤δ},
    ENNReal.ofReal ((w*(|actualReferenceFiberDrift ρ v z|)^(1+α)*
      Real.sqrt (actualReferenceFiberAuxEnergy n lam t
        (actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z)))^2)

theorem actualDegreeBallisticWeighted (n:ℕ) (hn:0<n) (lam T q α ρ c γ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:γ≤1)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let x:ℝ:=(n:ℝ)+1
    let t:=T*x
    let w:=x^(-q)
    let δ:=ballisticDegreeRadius c γ n
    let ht:1≤t:=by
      apply one_le_mul_of_one_le_of_one_le hT
      dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    ENNReal.ofReal (x⁻¹^3)*actualDegreeDriftLogMass n ρ v u≤
      ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)*
       (actualDegreeBallisticA n hn lam δ u)^(1/2:ℝ)*
       (actualDegreeBallisticZ n hn lam t w α ρ δ hlam ht v u)^(1/2:ℝ)+
      ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)*complexExchangeEnergy n u:=by
  intro x t w δ ht
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have hw:0<w:=Real.rpow_pos_of_pos hx0 _
  have h:=actualFreeDriftLogBallisticBound n hn lam t w α ρ δ hlam ht hw hα hα1 (ballisticDegreeRadius_pos c γ n) v u
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  let L:=ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q s T n)
  let H:=ENNReal.ofReal ((Real.pi^2/2)*(n:ℝ)*s^2*(Real.log (2+((n+1:ℕ):ℝ)/δ))^2)
  let A:=actualDegreeBallisticA n hn lam δ u
  let Z:=actualDegreeBallisticZ n hn lam t w α ρ δ hlam ht v u
  have hcoef:Real.sqrt t/w*(s^(1-α)*δ^((1-α)/2)*lowDriftLogConstant (1-α) (n+1))=
      ballisticLowCoeff (1-α) c γ q s T n:=by
    unfold ballisticLowCoeff t w
    change Real.sqrt (T*x)/x^(-q)*_ = _
    rw [Real.rpow_neg hx0.le,div_inv_eq_mul]
    dsimp [x,δ]; ring
  change actualDegreeDriftLogMass n ρ v u≤ENNReal.ofReal
      (Real.sqrt t/w*(s^(1-α)*δ^((1-α)/2)*lowDriftLogConstant (1-α) (n+1)))*
      A^(1/2:ℝ)*Z^(1/2:ℝ)+H*complexExchangeEnergy n u at h
  rw [hcoef] at h
  let W:=ENNReal.ofReal (x⁻¹^3)
  have hW:W≤1:=by
    rw [←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hInv:x⁻¹≤1:=inv_le_one_of_one_le₀ hx
    exact pow_le_one₀ (by positivity) hInv
  apply (mul_le_mul_left' h W).trans
  rw [mul_add]
  apply add_le_add
  · simpa only [one_mul] using mul_le_mul_right' hW (L*A^(1/2:ℝ)*Z^(1/2:ℝ))
  · rw [←mul_assoc]
    exact mul_le_mul_right' (ballisticHighDegreeCoeff c γ s hc hγ n) _

theorem actualAllDegreeBallisticWeighted (lam T q α ρ c γ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1)
    (v:Fin 2→ℝ) (u:ℕ→FiberPairLp):
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let δ:=ballisticDegreeRadius c γ
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (δ (k+1)) (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) v (u (k+1))
    let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    C≠⊤ ∧
    (∑'k:ℕ,ENNReal.ofReal ((x (k+1))⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1)))≤
      C*(∑'k:ℕ,A k)^(1/2:ℝ)*(∑'k:ℕ,Z k)^(1/2:ℝ)+
      ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)*
      (∑'k:ℕ,complexExchangeEnergy (k+1) (u (k+1))):=by
  intro x t w δ ht A Z C
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  let L:=fun n:ℕ=>ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q s T n)
  let H:=ENNReal.ofReal ((Real.pi^2/2)*s^2*(2+c)^2)
  refine ⟨ballisticLowCoeff_tsum _ _ _ _ _ _ (by linarith) hc hγ (by positivity) (by linarith),?_⟩
  calc
    _≤∑'k:ℕ,(L (k+1)*(A k)^(1/2:ℝ)*(Z k)^(1/2:ℝ)+H*complexExchangeEnergy (k+1) (u (k+1))):=by
      apply ENNReal.tsum_le_tsum
      intro k
      exact actualDegreeBallisticWeighted (k+1) (by omega) lam T q α ρ c γ hlam hT hα hα1 hc hγ1 v (u (k+1))
    _≤∑'k:ℕ,(L (k+1)*(∑'j:ℕ,A j)^(1/2:ℝ)*(∑'j:ℕ,Z j)^(1/2:ℝ)+H*complexExchangeEnergy (k+1) (u (k+1))):=by
      apply ENNReal.tsum_le_tsum
      intro k
      apply add_le_add_right
      exact mul_le_mul' (mul_le_mul_left' (ENNReal.rpow_le_rpow (ENNReal.le_tsum k) (by norm_num:0≤(1/2:ℝ))) _)
        (ENNReal.rpow_le_rpow (ENNReal.le_tsum k) (by norm_num:0≤(1/2:ℝ)))
    _≤_:=by
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_left (a:=H),ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
      apply add_le_add_right
      apply mul_le_mul_right'
      apply mul_le_mul_right'
      exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective L

#print axioms actualAllDegreeBallisticWeighted
#print axioms actualDegreeBallisticWeighted
end
end ASEPTwoPin
