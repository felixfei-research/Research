import ASEPActualPalmVacancyFiniteSupportLift
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmTaggedVacancyEnergy (ρ:ℝ) (a:Site) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):ℝ≥0∞:=
  ∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)

theorem actualPalmTaggedVacancyUpper (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):
    actualPalmTaggedVacancyEnergy ρ a j u≤4*(∑'n:ℕ,(n:ℝ≥0∞)*complexExchangeEnergy n (u n)):=by
  unfold actualPalmTaggedVacancyEnergy actualPalmFullTaggedCoefficients
  apply (actualVacancyGlobalMassContraction ρ hρ hρ1 a _).trans
  rw [←actualDegreeFamilyMassDisintegration (fun n=>actualPalmTaggedDifference j (u n)),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  simpa only [mul_assoc] using actualPalmTaggedDifferenceEnergy j n (u n)

def actualPalmSymmetricCoefficientEnergy (ρ:ℝ) (rx ry:ℝ≥0∞) (p:Fin 4→ℝ≥0∞) (u:ℕ→Finset Site→ℂ):ℝ≥0∞:=
  (∑'n:ℕ,actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (u n))+
    ∑ i:Fin 4,p i*actualPalmTaggedVacancyEnergy ρ (actualNearestLanding i) (actualNearestTagKind i) u

theorem actualPalmSymmetricCoefficientComparison (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (rx ry:ℝ≥0∞) (p:Fin 4→ℝ≥0∞) (u:ℕ→Finset Site→ℂ):
    min rx ry*(∑'n:ℕ,complexExchangeEnergy n (u n))≤250*actualPalmSymmetricCoefficientEnergy ρ rx ry p u ∧
    actualPalmSymmetricCoefficientEnergy ρ rx ry p u≤
      (40*max rx ry+4*(∑i:Fin 4,p i))*(∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (u n)):=by
  let E:=fun n:ℕ=>complexExchangeEnergy n (u n)
  let S:=fun n:ℕ=>actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (u n)
  let T:=fun i:Fin 4=>actualPalmTaggedVacancyEnergy ρ (actualNearestLanding i) (actualNearestTagKind i) u
  let W:=∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*E n
  have hl:min rx ry*(∑'n:ℕ,E n)≤250*(∑'n:ℕ,S n):=by
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    exact (actualNearestSymmetricCoefficientEnergy rx ry n (u n)).1
  have hu:(∑'n:ℕ,S n)≤40*max rx ry*W:=by
    rw [←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    apply ((actualNearestSymmetricCoefficientEnergy rx ry n (u n)).2).trans
    have hh: (1:ℝ≥0∞)≤((n+1:ℕ):ℝ≥0∞):=by exact_mod_cast Nat.succ_pos n
    simpa only [one_mul] using mul_le_mul_left' (mul_le_mul_right' hh (E n)) (40*max rx ry)
  have hT:∀i,T i≤4*W:=by
    intro i
    apply (actualPalmTaggedVacancyUpper ρ hρ hρ1 (actualNearestLanding i) (actualNearestTagKind i) u).trans
    apply mul_le_mul_left'
    apply ENNReal.tsum_le_tsum
    intro n
    apply mul_le_mul_right'
    exact_mod_cast Nat.le_succ n
  have ht:(∑i:Fin 4,p i*T i)≤4*(∑i:Fin 4,p i)*W:=by
    calc
      _≤∑i:Fin 4,p i*(4*W):=Finset.sum_le_sum fun i _=>mul_le_mul_left' (hT i) _
      _=_:=by rw [←Finset.sum_mul];ring
  change min rx ry*(∑'n:ℕ,E n)≤250*((∑'n:ℕ,S n)+∑i:Fin 4,p i*T i) ∧
    (∑'n:ℕ,S n)+∑i:Fin 4,p i*T i≤(40*max rx ry+4*(∑i:Fin 4,p i))*W
  constructor
  · exact hl.trans (mul_le_mul_left' (le_add_of_nonneg_right (zero_le _)) _)
  · exact (add_le_add hu ht).trans_eq (by ring)

#print axioms actualPalmSymmetricCoefficientComparison
end
end ASEPTwoPin
