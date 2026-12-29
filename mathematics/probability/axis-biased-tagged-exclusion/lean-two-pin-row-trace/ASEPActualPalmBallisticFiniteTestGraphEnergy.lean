import ASEPActualPalmBallisticFiniteHomogeneousTestSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPalmFiniteHomogeneousGraphEnergyUpper (D:Finset ℕ) (H:ℕ→GlobalCloudL2)
    (hH:∀k B,B.card≠k+1→H k B=0) (m:ℕ) (hm:∀k∈D,k+1≤m)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ):
    ∃ a∈(actualPalmDegreeGraph ρ p m).topologicalClosure,a.1=actualFiniteHomogeneousTestSum D H ∧
      ENNReal.ofReal lam*ENNReal.ofReal (‖a.1‖^2)+ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
        ∑k∈D,(ENNReal.ofReal lam*ENNReal.ofReal (‖H k‖^2)+
          (actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞))*complexExchangeEnergy (k+1) (H k)):=by
  have hdeg:=actualFiniteHomogeneousTestSumDegreeAtMost D H hH m hm
  obtain ⟨a,ha,he⟩:=actualPalmDegreeGraphFirstRangeContains ρ hρ hρ1 p hp hpos m _ hdeg
  refine ⟨a,ha,he,?_⟩
  have hUpper:=actualPalmClosedDegreeGraphReferenceUpper ρ hρ hρ1 p hp hpos m a ha
  rw [he,actualPalmFiniteDegreeWeightedReferenceEq m _ hdeg,actualFiniteHomogeneousTestSumReference D H hH] at hUpper
  rw [he,actualFiniteHomogeneousTestSumMass D H hH]
  apply (add_le_add_left hUpper _).trans_eq
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_assoc]

theorem actualPalmBallisticFiniteTestGraphEnergyBound (D:Finset ℕ) (m:ℕ) (hm:∀k∈D,k+1≤m)
    (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hq:0≤q)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4))
    (v:Fin 2→ℝ) (f:GlobalCloudL2):
    let u:=fun n=>actualCloudDegreeLpRestriction f n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    ∃ a∈(actualPalmDegreeGraph ρ p m).topologicalClosure,a.1=actualFiniteHomogeneousTestSum D H ∧
      ENNReal.ofReal lam*ENNReal.ofReal (‖a.1‖^2)+ENNReal.ofReal (-(inner ℂ a.1 a.2).re)≤
        ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2)*(∑k∈D,Z k):=by
  intro u x t w ht H Z
  have hH:∀k B,B.card≠k+1→H k B=0:=fun k=>actualBallisticTestHomogeneous (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
  obtain ⟨a,ha,he,hU⟩:=actualPalmFiniteHomogeneousGraphEnergyUpper D H hH m hm ρ hρ hρ1 p hp hpos lam
  refine ⟨a,ha,he,hU.trans ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hC:actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (t (k+1)/4):=by
    simpa only [t,x,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hTC k
  have hG:=actualBallisticTestCloudGraphEnergyBound (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
  dsimp only at hG
  rw [←actualBallisticDegreeZFullExact (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))] at hG
  change ENNReal.ofReal lam*homogeneousSqMass (k+1) (H k)+ENNReal.ofReal (t (k+1)/4)*complexExchangeEnergy (k+1) (H k)≤ENNReal.ofReal ((w (k+1)*(actualBallisticDriftBound ρ v)^α)^2)*Z k at hG
  rw [actualPalmHomogeneousMassExact _ _ (hH k)] at hG
  have hw:0≤w (k+1)∧w (k+1)≤1:=by
    unfold w x
    exact ⟨Real.rpow_nonneg (by positivity) _,Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show 0≤(k:ℝ) by positivity]) (by linarith)⟩
  have hs:0≤actualBallisticDriftBound ρ v:=zero_le_one.trans (le_max_left _ _)
  have hW:ENNReal.ofReal ((w (k+1)*(actualBallisticDriftBound ρ v)^α)^2)≤ENNReal.ofReal (((actualBallisticDriftBound ρ v)^α)^2):=by
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (mul_nonneg hw.1 (Real.rpow_nonneg hs _))
    exact mul_le_of_le_one_left (Real.rpow_nonneg hs _) hw.2
  exact ((add_le_add_left (mul_le_mul_right' hC _) _).trans hG).trans (mul_le_mul_right' hW _)

#print axioms actualPalmFiniteHomogeneousGraphEnergyUpper
#print axioms actualPalmBallisticFiniteTestGraphEnergyBound
end
end ASEPTwoPin
