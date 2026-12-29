import ASEPActualPalmGraphSymmetricPairCauchy
import ASEPActualPalmStripCycleTrueGraphSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmBallisticFiniteTestSymmetricStripBound (D:Finset ℕ) (m:ℕ) (hm:∀k∈D,k+1≤m)
    (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:0≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4))
    (v:Fin 2→ℝ) (f:GlobalCloudL2×GlobalCloudL2) (hf:f∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    ∃ a∈(actualPalmDegreeGraph ρ p m).topologicalClosure,a.1=actualFiniteHomogeneousTestSum D H ∧
      ENNReal.ofReal (‖actualPalmGraphSymmetricPair a f‖^2)≤
        ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2)*ENNReal.ofReal (actualPalmGraphEnergy f)*(∑k∈D,Z k) ∧
      ENNReal.ofReal (‖actualStripCyclePair ρ hρ.le hρ1.le f.1 a.1‖^2)≤
        ENNReal.ofReal (((324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
          (500/min ((p 0+p 1)/8) ((p 2+p 3)/8)))^2)*
          ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2)*ENNReal.ofReal (actualPalmGraphEnergy f)*(∑k∈D,Z k):=by
  intro u x t w ht H Z
  obtain ⟨a,ha,he,hE⟩:=actualPalmBallisticFiniteTestGraphEnergyBound D m hm lam T q α ρ hlam hT hα hq hρ hρ1 p hp hpos hTC v f.1
  refine ⟨a,ha,he,?_⟩
  have haG:=actualPalmDegreeGraphClosedSubset ρ p m ha
  have hEa:ENNReal.ofReal (actualPalmGraphEnergy a)≤ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2)*(∑k∈D,Z k):=
    (le_add_left (le_refl _)).trans hE
  have ha0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a haG
  have hf0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos f hf
  constructor
  · have h:=ENNReal.ofReal_le_ofReal (actualPalmGraphSymmetricPairSqBound ρ hρ hρ1 p hp hpos a f haG hf)
    rw [ENNReal.ofReal_mul ha0] at h
    exact h.trans ((mul_le_mul_right' hEa _).trans_eq (by ring))
  · let C:ℝ:=(324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
          (500/min ((p 0+p 1)/8) ((p 2+p 3)/8))
    have hC:0≤C:=by unfold C;positivity
    have h:=actualStripCycleTrueGraphSector ρ hρ hρ1 p hp hpos hx hy f a hf haG
    change _≤C*Real.sqrt (actualPalmGraphEnergy f)*Real.sqrt (actualPalmGraphEnergy a) at h
    have hs:=ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [mul_pow,mul_pow,Real.sq_sqrt hf0,Real.sq_sqrt ha0,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _)] at hs
    exact hs.trans ((mul_le_mul_left' hEa _).trans_eq (by unfold C;ring))

#print axioms actualPalmBallisticFiniteTestSymmetricStripBound
end
end ASEPTwoPin
