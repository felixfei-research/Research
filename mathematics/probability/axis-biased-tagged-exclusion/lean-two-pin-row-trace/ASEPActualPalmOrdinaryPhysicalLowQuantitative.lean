import ASEPActualPalmOrdinaryLowQuantitative
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualDiagonalDifferenceTranslate (p k:Fin 2→ℤ) (g:Finset Site→ℂ):
    actualDiagonalCloudDifference p (actualDiagonalCloudTranslate k g)=actualDiagonalCloudTranslate k (actualDiagonalCloudDifference p g):=by
  funext B
  unfold actualDiagonalCloudDifference actualDiagonalCloudTranslate
  change g (jointShiftCloud (-k) (jointShiftCloud (-p) B))-g (jointShiftCloud (-k) B)=g (jointShiftCloud (-p) (jointShiftCloud (-k) B))-g (jointShiftCloud (-k) B)
  rw [jointShiftCloud_add,jointShiftCloud_add,add_comm (-p) (-k)]

theorem actualPalmOrdinaryPhysicalLowQuantitative (axis:Fin 2) (rev:Bool) (γ c C ρ:ℝ)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hr1:∀n,r n≤1) (hrtail:∀n,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hU:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤),
    let p:Fin 2→ℤ:=if rev then Pi.single axis 1 else -(Pi.single axis 1)
    let j:=actualPalmReverseTagKind (actualOrdinaryUnitTag axis rev)
    (∑'k:ℕ,actualDegreeLowMass (k+1) (by omega) (r (k+1))
      (actualDiagonalCloudDifference p (u (k+1))) (actualDiagonalCloudDifference_l2 p _ (hu (k+1))))≤
      K*((∑'n,complexExchangeEnergy n (u n))+(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ (squeezeSite (actualPalmDirection j)) (actualPalmFullTaggedCoefficients j u) B‖^2))):=by
  let j:=actualPalmReverseTagKind (actualOrdinaryUnitTag axis rev)
  let k:=actualPalmConjugation j
  let a:=squeezeSite (actualPalmDirection j)
  let a':=jointSiteShiftEquiv (-k) a
  have hj:actualPalmConjugateKind j=actualOrdinaryUnitTag axis rev:=by fin_cases axis <;> cases rev <;> rfl
  obtain ⟨K,hK,hKb⟩:=actualOrdinaryLowShiftQuantitative axis rev γ c C ρ hγ hγ1 hc hC hρ a' r hr hr1 hrtail
  refine ⟨K,hK,?_⟩
  intro u hu hU hE p j'
  let g:=fun n=>actualDiagonalCloudTranslate (-k) (u n)
  let hg:=fun n=>actualDiagonalCloudTranslate_l2 (-k) (u n) (hu n)
  have hgc:∀n B,B.card≠n→g n B=0:=by
    intro n B hB
    unfold g actualDiagonalCloudTranslate
    exact hU n _ (by rwa [jointShiftCloud_card])
  have hEeq:(∑'n,complexExchangeEnergy n (g n))=∑'n,complexExchangeEnergy n (u n):=by unfold g;simp_rw [actualCloudTranslateEnergy]
  have hGE:(∑'n,complexExchangeEnergy n (g n))≠⊤:=by rw [hEeq];exact hE
  have h:=hKb g hg hgc hGE
  have hWeq:(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2))=
      ∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients (actualOrdinaryUnitTag axis rev) g) B‖^2):=by
    rw [actualPalmFullVacancyTranslate,hj]
    let e:Finset Site≃Finset Site:=⟨jointShiftCloud (-k),jointShiftCloud k,by intro B;rw [jointShiftCloud_add,neg_add_cancel,jointShiftCloud_zero'],by intro B;rw [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero']⟩
    change (∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients (actualOrdinaryUnitTag axis rev) g) (jointShiftCloud (-k) B)‖^2))=_
    exact e.tsum_eq (fun B=>ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients (actualOrdinaryUnitTag axis rev) g) B‖^2))
  have hL (m:ℕ):actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudDifference p (g (m+1))) (actualDiagonalCloudDifference_l2 p _ (hg (m+1)))=
      actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudDifference p (u (m+1))) (actualDiagonalCloudDifference_l2 p _ (hu (m+1))):=by
    let A:=actualDiagonalCloudDifference p (u (m+1))
    let hA:=actualDiagonalCloudDifference_l2 p _ (hu (m+1))
    have he:actualDiagonalCloudDifference p (g (m+1))=actualDiagonalCloudTranslate (-k) A:=actualDiagonalDifferenceTranslate p (-k) (u (m+1))
    rw [show actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudDifference p (g (m+1))) (actualDiagonalCloudDifference_l2 p _ (hg (m+1)))=
      actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudTranslate (-k) A) (actualDiagonalCloudTranslate_l2 (-k) A hA) by congr 1]
    unfold actualDegreeLowMass
    rw [actualPhysicalBallTranslate,actualDiagonalCloudTranslateMass]
  change (∑'m:ℕ,actualDegreeLowMass (m+1) (by omega) (r (m+1)) (actualDiagonalCloudDifference p (g (m+1))) (actualDiagonalCloudDifference_l2 p _ (hg (m+1))))≤
    K*((∑'n,complexExchangeEnergy n (g n))+(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients (actualOrdinaryUnitTag axis rev) g) B‖^2))) at h
  simp_rw [hL,hEeq,←hWeq] at h
  exact h

#print axioms actualDiagonalDifferenceTranslate
#print axioms actualPalmOrdinaryPhysicalLowQuantitative
end
end ASEPTwoPin
