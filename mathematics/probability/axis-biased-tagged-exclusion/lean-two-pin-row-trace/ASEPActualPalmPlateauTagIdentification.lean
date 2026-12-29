import ASEPActualPalmCompletedPlateauBulkStrong
import ASEPActualPalmVacancyCutoffTrueUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPalmTaggedSamePositiveDegrees (j:TaggedShiftKind) (g h:Finset Site→ℂ)
    (he:∀B:Finset Site,B.Nonempty→g B=h B):
    actualPalmTaggedDifference j g=actualPalmTaggedDifference j h:=by
  funext B
  simp_rw [actualPalmTaggedDifferenceExact,actualCloudPermutation]
  by_cases hB:B.Nonempty
  · rw [he B hB,he _ (by simpa using hB)]
  · have h0:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hB
    simp [h0]

theorem actualPalmVacancyPlateauTagDifference (ρ:ℝ) (j:TaggedShiftKind) (a:Site)
    (q:ℕ→UnitTorus2→ℝ) (hq:∀n,Measurable (q n)) (hb:∀n z,0≤q n z∧q n z≤1)
    (g h:GlobalCloudL2)
    (he:∀n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction h n=actualFixedCutoffLp n hn (q n) (hq _) (hb _) g):
    let u:=actualCloudDegreeRestriction g
    let hu:=fun n=>actualReferenceVecL2 (actualCloudDegreeLpRestriction g n)
    let Fu:=fun n=>actualDegreeBoundedCutoff n (q n) (hq _) (hb _) (u n) (hu n)
    actualVacancyBlock ρ a (actualPalmTaggedDifference j (fun B=>h B-g B))=
      actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j (fun n B=>Fu n B-u n B)):=by
  intro u hu Fu
  apply congrArg (actualVacancyBlock ρ a)
  let f:=fun B:Finset Site=>Fu B.card B-u B.card B
  have hf:∀B:Finset Site,B.Nonempty→h B-g B=f B:=by
    intro B hB
    rw [actualPackedPositiveDegreeAgreement q hq hb g h he B hB,actualPackedCutoffLpCoe]
    unfold f Fu u
    rw [actualDegreeCutoffAgree B.card _ _ _ _ _ (actualReferenceVecL2 g) (actualReferenceVecL2 (actualCloudDegreeLpRestriction g B.card)) (fun C hC=>by change g C=actualCloudDegreeRestriction g B.card C; simp [actualCloudDegreeRestriction,hC]) B rfl]
    simp [actualCloudDegreeRestriction]
    rfl
  rw [actualPalmTaggedSamePositiveDegrees j _ f hf]
  funext B
  unfold actualPalmFullTaggedCoefficients
  simp_rw [actualPalmTaggedDifferenceExact,actualCloudPermutation]
  unfold f
  rw [Finset.card_map]

theorem actualPalmTagGraphRestrictionMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure) (i:Fin 4):
    ENNReal.ofReal (‖actualPalmTagArrowRestriction i (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha)‖^2)=
    ENNReal.ofReal (p i)*(∑'B:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) a.1 B‖^2)):=by
  rw [actualGlobalCloudL2_mass]
  change (∑'B:Finset Site,ENNReal.ofReal (‖(Real.sqrt (p i):ℂ)*actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) a.1 B‖^2))=_
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp i),ENNReal.ofReal_mul (hp i),ENNReal.tsum_mul_left]

#print axioms actualPalmTaggedSamePositiveDegrees
#print axioms actualPalmVacancyPlateauTagDifference
#print axioms actualPalmTagGraphRestrictionMass
end
end ASEPTwoPin
