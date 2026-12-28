import ASEPActualVacancyDegreeComponents
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualDegreeLowMass (n:ℕ) (hn:0<n) (δ:ℝ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):ℝ≥0∞:=
  homogeneousSqMass n (actualPhysicalBallProjection n hn δ f hf)

theorem actualDegreeLowMassAdd (n:ℕ) (hn:0<n) (δ:ℝ) (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeLowMass n hn δ (fun B=>f B+g B) (actualL2_add f g hf hg)≤
      2*(actualDegreeLowMass n hn δ f hf+actualDegreeLowMass n hn δ g hg):=
  actualProjectedBallMassAdd n hn δ f g hf hg

theorem actualDegreeLowMassScale (n:ℕ) (hn:0<n) (δ:ℝ) (c:ℂ) (f:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2):
    actualDegreeLowMass n hn δ (fun B=>c*f B) (actualL2_scale c f hf)=
      ENNReal.ofReal (‖c‖^2)*actualDegreeLowMass n hn δ f hf:=
  actualProjectedBallMassScale n hn δ c f hf

theorem actualVacancyProjectedRecovery (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (hV:∀ n,Summable fun B=>‖V n B‖^2)
    (n:ℕ) (hn:0<n) (δ:ℝ):
    ENNReal.ofReal (‖(1-(ρ:ℂ))‖^2)*actualDegreeLowMass n hn δ (V n) (hV n)≤
      2*(2*(2*(actualDegreeLowMass n hn δ (actualVacancyDegreeOutput ρ a V n) (actualVacancyDegreeOutput_l2 ρ a V hV n)+
        ENNReal.ofReal (‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖^2)*actualDegreeLowMass n hn δ (actualPinCreation a (V (n-1))) (actualPinCreation_l2 a _ (hV (n-1))))+
        ENNReal.ofReal (‖(Real.sqrt (ρ*(1-ρ)):ℂ)‖^2)*actualDegreeLowMass n hn δ (pinSlice a (V (n+1))) (pinSlice_l2 _ a (hV (n+1))))+
        ENNReal.ofReal (‖(1-2*(ρ:ℂ))‖^2)*actualDegreeLowMass n hn δ (actualPinCreation a (pinSlice a (V n))) (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV n)))):=by
  let W:=actualVacancyDegreeOutput ρ a V n
  let hW:=actualVacancyDegreeOutput_l2 ρ a V hV n
  let c:ℂ:=Real.sqrt (ρ*(1-ρ))
  let d:ℂ:=1-2*(ρ:ℂ)
  let A:=fun B=>c*actualPinCreation a (V (n-1)) B
  let hA:=actualL2_scale c _ (actualPinCreation_l2 a (V (n-1)) (hV (n-1)))
  let B:=fun X=>c*pinSlice a (V (n+1)) X
  let hB:=actualL2_scale c _ (pinSlice_l2 (V (n+1)) a (hV (n+1)))
  let D:=fun X=>d*actualPinCreation a (pinSlice a (V n)) X
  let hD:=actualL2_scale d _ (actualPinCreation_l2 a _ (pinSlice_l2 (V n) a (hV n)))
  have hl:actualDegreeLowMass n hn δ (fun X=>(1-(ρ:ℂ))*V n X) (actualL2_scale _ _ (hV n))=
    actualDegreeLowMass n hn δ (fun X=>((W X+A X)+B X)+D X) (actualL2_add _ _ (actualL2_add _ _ (actualL2_add W A hW hA) hB) hD):=by
    congr 1
    funext X
    exact actualVacancyDegreeRecovery ρ a V n X
  rw [←actualDegreeLowMassScale n hn δ _ _ (hV n),hl]
  apply (actualDegreeLowMassAdd n hn δ (fun X=>(W X+A X)+B X) D (actualL2_add _ _ (actualL2_add W A hW hA) hB) hD).trans
  apply mul_le_mul_left'
  apply add_le_add
  · apply (actualDegreeLowMassAdd n hn δ (fun X=>W X+A X) B (actualL2_add W A hW hA) hB).trans
    apply mul_le_mul_left'
    apply add_le_add
    · apply (actualDegreeLowMassAdd n hn δ W A hW hA).trans
      apply mul_le_mul_left'
      unfold A W
      rw [actualDegreeLowMassScale n hn δ c _ (actualPinCreation_l2 a _ (hV (n-1)))]
    · unfold B
      rw [actualDegreeLowMassScale n hn δ c _ (pinSlice_l2 _ a (hV (n+1)))]
  · unfold D
    rw [actualDegreeLowMassScale n hn δ d _ (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV n)))]

#print axioms actualVacancyProjectedRecovery
end
end ASEPTwoPin
