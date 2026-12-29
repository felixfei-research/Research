import ASEPActualPalmCompletedCutoffDefectIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmPackedSquaredLiftFirst (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (P Q:ℕ→UnitTorus2→ℝ) (hP:∀n,Measurable (P n)) (hPb:∀n z,0≤P n z∧P n z≤1)
    (hQ:∀n,Measurable (Q n)) (hQb:∀n z,0≤Q n z∧Q n z≤1) (he:∀n z,Q n z=P n z^2)
    (J:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos→L[ℂ] (actualPalmCylinderGraph ρ p).topologicalClosure)
    (hJ:∀a ha n hn,actualCloudDegreeLpRestriction (J ⟨actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a ha⟩).1.1 n=
      actualFixedCutoffLp n hn (Q n) (hQ _) (hQb _) a.1)
    (hJ0:∀u,(J u).1.1 ∅=0)
    (a:(actualPalmCylinderGraph ρ p).topologicalClosure) (ha0:a.1.1 ∅=0):
    (J ⟨actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos a,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩).1.1=
      actualPackedCutoffLp P hP hPb (actualPackedCutoffLp P hP hPb a.1.1):=by
  let A:=J ⟨actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos a,actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2⟩
  have H:(fun n z=>P n z^2)=Q:=funext fun n=>funext fun z=>(he n z).symm
  rw [actualPackedCutoffLpSquared]
  have hq:actualPackedCutoffLp (fun n z=>P n z^2) (fun n=>(hP n).pow_const 2) (fun n z=>⟨sq_nonneg _,by nlinarith [(hPb n z).1,(hPb n z).2,mul_nonneg (hPb n z).1 (sub_nonneg.mpr (hPb n z).2)]⟩) a.1.1=actualPackedCutoffLp Q hQ hQb a.1.1:=by
    subst Q
    rfl
  rw [hq]
  apply lp.ext;funext B
  by_cases h:B.card=0
  · rw [Finset.card_eq_zero.mp h]
    rw [hJ0,actualPackedCutoffLpCoe]
    simp [actualDegreeBoundedCutoff,ha0]
  · have hn:0<B.card:=by omega
    have hA:=congrArg (fun u:GlobalCloudL2=>u B) (hJ a.1 a.2 B.card hn)
    change actualCloudDegreeRestriction A.1.1 B.card B=actualFixedCutoffLp B.card hn (Q B.card) _ _ a.1.1 B at hA
    simp only [actualCloudDegreeRestriction,if_true] at hA
    rw [hA,actualPackedCutoffLpCoe]
    change actualPhysicalBoundedMultiplier B.card hn (Q B.card) (hQ _) (hQb _) a.1.1 _ B=
      actualDegreeBoundedCutoff B.card (Q B.card) (hQ _) (hQb _) a.1.1 _ B
    rw [actualDegreeBoundedCutoff,dif_pos hn]

#print axioms actualPalmPackedSquaredLiftFirst
end
end ASEPTwoPin
