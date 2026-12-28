import ASEPActualWeightedSqueezedEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualTaggedVacancyEnergy (ρ:ℝ) (a:Site) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):ℝ≥0∞:=
  ∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)

theorem actualTaggedVacancyUpper (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site)
    (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ):
    actualTaggedVacancyEnergy ρ a j u≤4*(∑'n:ℕ,(n:ℝ≥0∞)*complexExchangeEnergy n (u n)):=by
  unfold actualTaggedVacancyEnergy actualFullTaggedCoefficients
  apply (actualVacancyGlobalMassContraction ρ hρ hρ1 a _).trans
  rw [←actualDegreeFamilyMassDisintegration (fun n=>actualTaggedDifference j (u n)),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  simpa only [mul_assoc] using actualTaggedDifferenceEnergy j n (u n)

def actualNearestTagKind (i:Fin 4):TaggedShiftKind:=
  if i=0 then .horizontalForward else if i=1 then .horizontalReverse else if i=2 then .verticalForward else .verticalReverse

def actualNearestLanding (i:Fin 4):Site:=
  if i=0 then squeezeSite (1,0) else if i=1 then squeezeSite (-1,0) else if i=2 then squeezeSite (0,1) else squeezeSite (0,-1)

def actualSymmetricCoefficientEnergy (ρ:ℝ) (rx ry:ℝ≥0∞) (p:Fin 4→ℝ≥0∞) (u:ℕ→Finset Site→ℂ):ℝ≥0∞:=
  (∑'n:ℕ,actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (u n))+
    ∑ i:Fin 4,p i*actualTaggedVacancyEnergy ρ (actualNearestLanding i) (actualNearestTagKind i) u

theorem actualSymmetricCoefficientComparison (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (rx ry:ℝ≥0∞) (p:Fin 4→ℝ≥0∞) (u:ℕ→Finset Site→ℂ):
    min rx ry*(∑'n:ℕ,complexExchangeEnergy n (u n))≤250*actualSymmetricCoefficientEnergy ρ rx ry p u ∧
    actualSymmetricCoefficientEnergy ρ rx ry p u≤
      (40*max rx ry+4*(∑i:Fin 4,p i))*(∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (u n)):=by
  let E:=fun n:ℕ=>complexExchangeEnergy n (u n)
  let S:=fun n:ℕ=>actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (u n)
  let T:=fun i:Fin 4=>actualTaggedVacancyEnergy ρ (actualNearestLanding i) (actualNearestTagKind i) u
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
    apply (actualTaggedVacancyUpper ρ hρ hρ1 (actualNearestLanding i) (actualNearestTagKind i) u).trans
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

#print axioms actualSymmetricCoefficientComparison
end
end ASEPTwoPin
