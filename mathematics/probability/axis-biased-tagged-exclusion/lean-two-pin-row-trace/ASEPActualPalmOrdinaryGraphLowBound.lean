import ASEPActualPalmOrdinaryGlobalStrongFromLow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def actualPalmOrdinaryGraphLow (axis:Fin 2) (rev:Bool) (γ c C:ℝ) (g:GlobalCloudL2):ℝ≥0∞:=
  let u:=fun n=>actualCloudDegreeLpRestriction g n
  ∑'m:ℕ,homogeneousSqMass (m+1) (actualDiagonalCloudDifference (if rev then Pi.single axis 1 else -(Pi.single axis 1))
      (actualFixedBallLp (m+1) (by omega) (min 1 (C*actualVacancyCutoffDelta γ c (m+1))) (u (m+1))))

theorem actualPalmOrdinaryGraphLowBound (axis:Fin 2) (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3):
    ∃K:ℝ≥0∞,K≠⊤∧∀f:(actualPalmCylinderGraph ρ p).topologicalClosure,
      let R:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy
      let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
      actualPalmCommonGraphE f.1.1+actualPalmOrdinaryGraphLow axis rev γ c C f.1.1≤
      K*ENNReal.ofReal ((‖R f‖+‖G f‖)^2):=by
  let r:=fun n=>min 1 (C*actualVacancyCutoffDelta γ c n)
  have hr:∀n,0≤r n:=fun n=>le_min (by norm_num) (mul_nonneg hC.le (actualVacancyCutoffDelta_pos _ _ _).le)
  obtain ⟨K,hK,hKb⟩:=actualPalmOrdinaryPhysicalLowQuantitative axis rev γ c C ρ hγ hγ1 hc hC hρ1 r hr (fun n=>min_le_left _ _) (fun n=>min_le_right _ _)
  let d:=min (p 0+p 1) (p 2+p 3)
  let K0:=1+K*(1+ENNReal.ofReal (2/d))
  have hK0:K0≠⊤:=by unfold K0;finiteness
  refine ⟨K0,hK0,?_⟩
  intro f R G
  let u:=fun n=>actualCloudDegreeLpRestriction f.1.1 n
  let hu:=fun n=>actualReferenceVecL2 (u n)
  let j:=actualPalmReverseTagKind (actualOrdinaryUnitTag axis rev)
  have hE:(∑'n,complexExchangeEnergy n (u n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy f.1 f.2).1
  have h:=hKb (fun n=>u n) hu (fun n=>actualCloudDegreeLpHomogeneous _ _) hE
  let k:Fin 2→ℤ:=if rev then Pi.single axis 1 else -(Pi.single axis 1)
  have hL (m:ℕ):homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (r (m+1)) (u (m+1))))=
      actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudDifference k (u (m+1))) (actualDiagonalCloudDifference_l2 k _ (hu (m+1))):=by
    unfold actualDegreeLowMass
    rw [actualOrdinaryBallDifferenceCommute (m+1) (by omega) (r (m+1)) k (u (m+1)) (hu (m+1))]
  have hW:(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) (actualPalmFullTaggedCoefficients j (fun n=>u n)) B‖^2))=
      actualPalmPhysicalMarkMass ρ j f.1.1:=by
    unfold u actualPalmPhysicalMarkMass actualPalmTaggedMarkOperator
    change (∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) (actualPalmFullTaggedCoefficients j (actualCloudDegreeRestriction f.1.1)) B‖^2))=_
    rw [actualPalmFullTagDegreeRestriction]
  have hLo:actualPalmOrdinaryGraphLow axis rev γ c C f.1.1≤K*(actualPalmCommonGraphE f.1.1+actualPalmPhysicalMarkMass ρ j f.1.1):=by
    unfold actualPalmOrdinaryGraphLow
    change (∑'m:ℕ,homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (r (m+1)) (u (m+1)))))≤_
    simp_rw [hL]
    rw [←hW]
    exact h
  let B:=ENNReal.ofReal ((‖R f‖+‖G f‖)^2)
  have hR:actualPalmCommonGraphE f.1.1≤B:=by
    rw [actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p hp hpos hx hy f]
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (by unfold R;linarith [norm_nonneg (G f)])
  have hGb:ENNReal.ofReal (‖G f‖^2)≤B:=by
    apply ENNReal.ofReal_le_ofReal
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (by linarith [norm_nonneg (R f)])
  have hWb:= (actualPalmPhysicalMarkAxisNorm ρ hρ hρ1 p hp hpos hx hy f j).trans (mul_le_mul_left' hGb _)
  calc
    _≤B+K*(B+ENNReal.ofReal (2/d)*B):=add_le_add hR (hLo.trans (mul_le_mul_left' (add_le_add hR hWb) _))
    _=K0*B:=by unfold K0;ring

#print axioms actualPalmOrdinaryGraphLowBound
end
end ASEPTwoPin
