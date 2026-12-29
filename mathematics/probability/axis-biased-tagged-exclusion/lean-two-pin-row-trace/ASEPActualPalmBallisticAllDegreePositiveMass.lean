import ASEPActualPalmBallisticPositiveMassGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCloudDegreeLpHomogeneous (u:GlobalCloudL2) (n:ℕ):
    ∀ B,B.card≠n→actualCloudDegreeLpRestriction u n B=0:=by
  intro B hB
  change actualCloudDegreeRestriction u n B=0
  simp [actualCloudDegreeRestriction,hB]

theorem actualCloudDegreeMassSum (u:GlobalCloudL2):
    (∑'n:ℕ,ENNReal.ofReal (‖actualCloudDegreeLpRestriction u n‖^2))=ENNReal.ofReal (‖u‖^2):=by
  simp_rw [←actualPalmHomogeneousMassExact _ _ (actualCloudDegreeLpHomogeneous u _)]
  rw [show ‖u‖^2=∑'B:Finset Site,‖u B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (actualReferenceVecL2 u)]
  unfold homogeneousSqMass
  rw [ENNReal.tsum_comm]
  apply tsum_congr;intro B
  rw [tsum_eq_single B.card]
  · simp [actualCloudDegreeLpRestriction,actualCloudDegreeRestriction]
  · intro k hk;simp [Ne.symm hk]

theorem actualDegreeBallisticA_le_mass_energy (n:ℕ) (hn:0<n) (lam δ:ℝ) (hlam:0≤lam) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    actualDegreeBallisticA n hn lam δ u≤ENNReal.ofReal lam*ENNReal.ofReal (‖u‖^2)+ENNReal.ofReal (1/4:ℝ)*complexExchangeEnergy n u:=by
  rw [←actualPalmHomogeneousMassExact n u hu,←actualReferenceFiberAuxEnergyIntegral n hn lam 1 hlam (by norm_num)]
  unfold actualDegreeBallisticA
  change (∫⁻ z:UnitTorus2 in {z|physicalMomentumRadius z≤δ},ENNReal.ofReal (actualReferenceFiberAuxEnergy n lam 1 (actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z)))≤_
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem actualPositiveMassAllDegreeAZBound (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hq:0≤q) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (δ:ℕ→ℝ):
    let f:=fun n=>actualCloudDegreeLpRestriction u n
    let t:=fun n:ℕ=>T*((n:ℝ)+1)
    let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (δ (k+1)) (f (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (δ (k+1)) hlam (ht (k+1)) v (f (k+1))
    (∑'k:ℕ,A k)≤ENNReal.ofReal lam*ENNReal.ofReal (‖u‖^2)+ENNReal.ofReal (1/4:ℝ)*(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction u n)) ∧
      (∑'k:ℕ,Z k)≤ENNReal.ofReal ((actualBallisticDriftBound ρ v)^2*((actualBallisticDriftBound ρ v)^α)^2)*ENNReal.ofReal lam⁻¹*ENNReal.ofReal (‖u‖^2):=by
  intro f t w ht A Z
  have hMass:(∑'k:ℕ,ENNReal.ofReal (‖f (k+1)‖^2))≤ENNReal.ofReal (‖u‖^2):=by
    rw [←actualCloudDegreeMassSum u]
    exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  have hE:(∑'k:ℕ,complexExchangeEnergy (k+1) (f (k+1)))≤∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction u n):=
    ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _
  constructor
  · apply (ENNReal.tsum_le_tsum (fun k=>actualDegreeBallisticA_le_mass_energy (k+1) (by omega) lam (δ (k+1)) hlam.le (f (k+1)) (actualCloudDegreeLpHomogeneous u (k+1)))).trans
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul_left' hMass _) (mul_le_mul_left' hE _)
  · let s:=actualBallisticDriftBound ρ v
    let C:=ENNReal.ofReal (s^2*(s^α)^2)
    have hs:0<s:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hZ:∀k:ℕ,Z k≤C*ENNReal.ofReal lam⁻¹*ENNReal.ofReal (‖f (k+1)‖^2):=by
      intro k
      let n:=k+1
      have hw:0≤w n∧w n≤1:=by
        unfold w
        exact ⟨Real.rpow_nonneg (by positivity) _,Real.rpow_le_one_of_one_le_of_nonpos (by linarith [show 0≤(n:ℝ) by positivity]) (by linarith)⟩
      have h:= (actualBallisticDegreeZLeFull n (by omega) lam (t n) (w n) α ρ (δ n) hlam (ht n) hα v (f n)).trans
        (actualBallisticFullZPositiveMassBound n (by omega) lam (t n) (w n) α ρ hlam (ht n) hα v (f n) (actualCloudDegreeLpHomogeneous u n))
      apply h.trans
      have hC:ENNReal.ofReal (s^2*(w n*s^α)^2)≤C:=by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        have hW:(w n)^2≤1:=by simpa using (pow_le_pow_left₀ hw.1 hw.2 2)
        have hW':(w n)^2*(s^α)^2≤(s^α)^2:=by simpa using mul_le_mul_of_nonneg_right hW (sq_nonneg (s^α))
        exact mul_le_mul_of_nonneg_left hW' (sq_nonneg s)
      rw [ENNReal.ofReal_mul (by positivity:0≤lam⁻¹),←mul_assoc]
      exact mul_le_mul_right' (mul_le_mul_right' hC _) _
    apply (ENNReal.tsum_le_tsum hZ).trans
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_left' hMass _

#print axioms actualCloudDegreeLpHomogeneous
#print axioms actualCloudDegreeMassSum
#print axioms actualDegreeBallisticA_le_mass_energy
#print axioms actualPositiveMassAllDegreeAZBound
end
end ASEPTwoPin
