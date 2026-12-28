import ASEPActualPalmTaggedConjugacy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem actualPinCreationPermutationCovariant (e:Site≃Site) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPinCreation a (actualCloudPermutation e g) B=
      actualCloudPermutation e (actualPinCreation (e.symm a) g) B:=by
  unfold actualPinCreation actualCloudPermutation
  by_cases h:a∈B
  · have he: e.symm a∈B.map e.symm.toEmbedding:=(actualCloudPinMembership e a B).2 h
    simp only [h,if_true,he,Finset.map_erase]
    rfl
  · have he: e.symm a∉B.map e.symm.toEmbedding:=fun hh=>h ((actualCloudPinMembership e a B).1 hh)
    simp only [h,if_false,he]

theorem actualVacancyDegreeOutputPermutation (ρ:ℝ) (a:Site) (e:Site≃Site) (V:ℕ→Finset Site→ℂ) (n:ℕ):
    actualVacancyDegreeOutput ρ a (fun m=>actualCloudPermutation e (V m)) n=
      actualCloudPermutation e (actualVacancyDegreeOutput ρ (e.symm a) V n):=by
  funext B
  unfold actualVacancyDegreeOutput
  have hs:pinSlice a (actualCloudPermutation e (V n))=actualCloudPermutation e (pinSlice (e.symm a) (V n)):=funext (actualPinPermutationCovariant e a (V n))
  rw [hs]
  simp_rw [actualPinCreationPermutationCovariant,actualPinPermutationCovariant]
  unfold actualCloudPermutation
  rfl

theorem actualVacancyDegreeOutputTranslate (ρ:ℝ) (a:Site) (k:Fin 2→ℤ) (V:ℕ→Finset Site→ℂ) (n:ℕ):
    actualVacancyDegreeOutput ρ a (fun m=>actualDiagonalCloudTranslate k (V m)) n=
      actualDiagonalCloudTranslate k (actualVacancyDegreeOutput ρ (jointSiteShiftEquiv (-k) a) V n):=by
  have he:∀g:Finset Site→ℂ,actualDiagonalCloudTranslate k g=actualCloudPermutation (jointSiteShiftEquiv (-k)).symm g:=
    fun g=>funext (actualDiagonalCloudTranslatePermutation k g)
  simp_rw [he,actualVacancyDegreeOutputPermutation]
  rfl

theorem actualDegreeVacancyCommutatorTranslate (ρ:ℝ) (a:Site) (k:Fin 2→ℤ) (V:ℕ→Finset Site→ℂ)
    (hV:∀n,Summable fun B=>‖V n B‖^2) (p:ℕ→UnitTorus2→ℝ)
    (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1) (n:ℕ):
    actualDegreeVacancyCommutator ρ a (fun m=>actualDiagonalCloudTranslate k (V m))
      (fun m=>actualDiagonalCloudTranslate_l2 k (V m) (hV m)) p hp hb n=
      actualDiagonalCloudTranslate k (actualDegreeVacancyCommutator ρ (jointSiteShiftEquiv (-k) a) V hV p hp hb n):=by
  let W:=fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (V m) (hV m)
  have hW:(fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (actualDiagonalCloudTranslate k (V m))
    (actualDiagonalCloudTranslate_l2 k (V m) (hV m)))=fun m=>actualDiagonalCloudTranslate k (W m):=by
    funext m
    exact actualDegreeBoundedCutoffTranslate m (p m) (hp m) (hb m) k (V m) (hV m)
  unfold actualDegreeVacancyCommutator
  rw [hW,actualVacancyDegreeOutputTranslate]
  let G:=actualVacancyDegreeOutput ρ (jointSiteShiftEquiv (-k) a) V n
  have hG:=actualVacancyDegreeOutput_l2 ρ (jointSiteShiftEquiv (-k) a) V hV n
  have hEq:actualDegreeBoundedCutoff n (p n) (hp n) (hb n)
      (actualVacancyDegreeOutput ρ a (fun m=>actualDiagonalCloudTranslate k (V m)) n)
      (actualVacancyDegreeOutput_l2 ρ a (fun m=>actualDiagonalCloudTranslate k (V m)) (fun m=>actualDiagonalCloudTranslate_l2 k _ (hV m)) n)=
      actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualDiagonalCloudTranslate k G)
      (actualDiagonalCloudTranslate_l2 k G hG):=by
    congr 1
    exact actualVacancyDegreeOutputTranslate ρ a k V n
  rw [hEq,actualDegreeBoundedCutoffTranslate]
  rfl

#print axioms actualVacancyDegreeOutputTranslate
#print axioms actualDegreeVacancyCommutatorTranslate
end
end ASEPTwoPin
