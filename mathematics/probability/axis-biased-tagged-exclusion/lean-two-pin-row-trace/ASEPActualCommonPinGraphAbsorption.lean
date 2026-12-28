import ASEPActualCommonPinDegreePairSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 3000000

theorem actualCommonPinGraphAbsorption (D:Finset ℕ) (lam T q α ρ c γ eps:ℝ)
    (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (heps:0<eps)
    (v:Fin 2→ℝ) (a:Site) (u:ℕ→FiberPairLp) (child:ℕ→Finset Site→ℂ)
    (hchild:∀n,Summable fun B=>‖child n B‖^2) (hE:∀n,complexExchangeEnergy (n+1) (child n)≠⊤):
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let δ:=ballisticDegreeRadius c γ
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let A:=∑'k:ℕ,actualDegreeBallisticA (k+1) (by omega) lam (δ (k+1)) (u (k+1))
    let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) v (u (k+1))
    let C:=∑'n:ℕ,ENNReal.ofReal (ballisticLowCoeff (1-α) c γ q (|ρ| *(∑j:Fin 2,|v j|)) T n)
    let E:=∑'k:ℕ,complexExchangeEnergy (k+1) (u (k+1))
    A≠⊤→Z≠⊤→E≠⊤→
    ENNReal.ofReal ((∑k∈D,(x (k+1))⁻¹^3*‖actualCommonPinDriftPair (k+1) ρ v a (u (k+1)) (child (k+1)) (hchild (k+1))‖)^2)≤
      (9216000:ℝ≥0∞)*(ENNReal.ofReal eps*Z+ENNReal.ofReal (C.toReal^2/(4*eps))*A+
      ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)*E)*
      (∑k∈D,complexExchangeEnergy (k+2) (child (k+1))):=by
  intro x t w δ ht A Z C E hA hZ hEparent
  let M:=fun k:ℕ=>ENNReal.ofReal ((x (k+1))⁻¹^3)*actualDegreeDriftLogMass (k+1) ρ v (u (k+1))
  let H:=ENNReal.ofReal ((Real.pi^2/2)*(|ρ| *(∑j:Fin 2,|v j|))^2*(2+c)^2)
  have hb:=actualAllDegreeBallisticWeighted lam T q α ρ c γ hlam hT hα hα1 hc hγ hγ1 v u
  change C≠⊤ ∧ (∑'k:ℕ,M k)≤C*A^(1/2:ℝ)*Z^(1/2:ℝ)+H*E at hb
  have hY:=ballisticENNRealYoung C A Z hb.1 hA hZ eps heps
  have hW:(∑'k:ℕ,M k)≤ENNReal.ofReal eps*Z+ENNReal.ofReal (C.toReal^2/(4*eps))*A+H*E:=
    hb.2.trans (add_le_add_right hY _)
  have hf:(∑'k:ℕ,M k)≠⊤:=ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEparent⟩) hW
  let F:=D.image Nat.succ
  have hM:∀n∈F,ENNReal.ofReal (((n:ℝ)+1)⁻¹^3)*actualDegreeDriftLogMass n ρ v (u n)≠⊤:=by
    intro n hn
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hn
    exact ne_top_of_le_ne_top hf (ENNReal.le_tsum (f:=M) k)
  have hp:=actualCommonPinDegreePairSum F ρ v a u child hchild hE hM
  unfold F at hp
  rw [Finset.sum_image Nat.succ_injective.injOn,Finset.sum_image Nat.succ_injective.injOn,Finset.sum_image Nat.succ_injective.injOn] at hp
  change ENNReal.ofReal ((∑k∈D,(x (k+1))⁻¹^3*‖actualCommonPinDriftPair (k+1) ρ v a (u (k+1)) (child (k+1)) (hchild (k+1))‖)^2)≤
    9216000*(∑k∈D,M k)*(∑k∈D,complexExchangeEnergy (k+2) (child (k+1))) at hp
  exact hp.trans (mul_le_mul_right' (mul_le_mul_left' ((ENNReal.sum_le_tsum D : ∑k∈D,M k≤∑'k,M k).trans hW) _) _)

#print axioms actualCommonPinGraphAbsorption
end
end ASEPTwoPin
