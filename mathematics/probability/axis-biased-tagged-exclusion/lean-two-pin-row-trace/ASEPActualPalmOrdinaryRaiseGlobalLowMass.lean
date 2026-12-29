import ASEPActualPalmOrdinaryRaiseWeightUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualOrdinaryUnitTag (j:Fin 2) (rev:Bool):TaggedShiftKind:=
  if j=0 then (if rev then .horizontalReverse else .horizontalForward)
  else if rev then .verticalReverse else .verticalForward

theorem actualOrdinaryLowShiftFromVacancy (j:Fin 2) (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (a:Site) (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a
      (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let p:Fin 2→ℤ:=if rev then Pi.single j 1 else -(Pi.single j 1)
    let r:=fun n=>min 1 (C*actualVacancyCutoffDelta γ c n)
    (∑'k:ℕ,homogeneousSqMass (k+1) (actualDiagonalCloudDifference p (actualFixedBallLp (k+1) (by omega) (r (k+1)) (u (k+1)))))≠⊤:=by
  intro p r
  let hu:∀ n,Summable fun B:Finset Site=>‖u n B‖^2:=fun n=>by simpa using (lp.memℓp (u n)).summable (by norm_num)
  have hr:∀n,0≤r n:=fun n=>le_min (by norm_num) (mul_nonneg hC.le (actualVacancyCutoffDelta_pos _ _ _).le)
  have hr1:∀n,r n≤1:=fun n=>min_le_left _ _
  have hrt:∀n,r n≤C*actualVacancyCutoffDelta γ c n:=fun n=>min_le_right _ _
  have he (k:ℕ):homogeneousSqMass (k+1) (actualDiagonalCloudDifference p (actualFixedBallLp (k+1) (by omega) (r (k+1)) (u (k+1))))=
      actualDegreeLowMass (k+1) (by omega) (r (k+1)) (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1))):=by
    unfold actualDegreeLowMass
    rw [actualOrdinaryBallDifferenceCommute (k+1) (by omega) (r (k+1)) p (u (k+1)) (hu (k+1))]
  simp_rw [he]
  fin_cases j
  · cases rev
    · exact actualVacancyGeneralLowSummability γ c C ρ hγ hγ1 hc hC hρ .horizontalForward a (fun n=>u n) hu hU hE hW r hr ⟨0,fun n _=>hrt n⟩
    · exact actualVacancyGeneralLowSummability γ c C ρ hγ hγ1 hc hC hρ .horizontalReverse a (fun n=>u n) hu hU hE hW r hr ⟨0,fun n _=>hrt n⟩
  · exact actualOrdinaryVerticalLowShiftSummable rev γ c C ρ hγ hγ1 hc hC hρ a (fun n=>u n) hu hU hE (by simpa [actualOrdinaryUnitTag] using hW) r hr hr1 hrt

#print axioms actualOrdinaryLowShiftFromVacancy
end
end ASEPTwoPin
