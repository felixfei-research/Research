import ASEPActualPalmVacancyCylinderOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualCylinderCoefficientInner (u v:Finset Site→ℂ):ℂ:=
  ∑'B:Finset Site,star (u B)*v B

theorem actualCylinderCoefficientInnerSummable (V:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0):Summable (fun B=>star (u B)*v B):=
  summable_of_ne_finset_zero (s:=V.powerset) (by intro B hB;rw [hU B (fun h=>hB (Finset.mem_powerset.mpr h)),star_zero,zero_mul])

theorem actualCylinderCoefficientInnerVacancySelfAdjoint (ρ:ℝ) (a:Site) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualVacancyBlock ρ a v)=
      actualCylinderCoefficientInner (actualVacancyBlock ρ a u) v:=by
  unfold actualCylinderCoefficientInner
  let e:=actualVacancyPairEquiv a
  let f:=fun B:Finset Site=>star (u B)*actualVacancyBlock ρ a v B
  let g:=fun B:Finset Site=>star (actualVacancyBlock ρ a u B)*v B
  have hf:Summable f:=actualCylinderCoefficientInnerSummable V u _ hU
  have hg:Summable g:=actualCylinderCoefficientInnerSummable (insert a V) _ v (actualVacancyCylinderSupport ρ V a u hU)
  rw [←(e.tsum_eq f),←(e.tsum_eq g)]
  change (∑'c,(f∘e) c)=∑'c,(g∘e) c
  rw [(e.summable_iff.mpr hf).tsum_prod,(e.summable_iff.mpr hg).tsum_prod]
  apply tsum_congr;intro B
  rw [tsum_bool,tsum_bool]
  change star (u B.val)*actualVacancyBlock ρ a v B.val+star (u (insert a B.val))*actualVacancyBlock ρ a v (insert a B.val)=
    star (actualVacancyBlock ρ a u B.val)*v B.val+star (actualVacancyBlock ρ a u (insert a B.val))*v (insert a B.val)
  rw [actualVacancyBlock_empty ρ a v _ B.property,actualVacancyBlock_empty ρ a u _ B.property,
    actualVacancyBlock_occ ρ a v _ (Finset.mem_insert_self _ _),actualVacancyBlock_occ ρ a u _ (Finset.mem_insert_self _ _),Finset.erase_insert B.property]
  simp only [Complex.star_def,map_sub,map_mul,map_one,Complex.conj_ofReal]
  ring

def actualCylinderCloudEquiv (e:Site≃Site):Finset Site≃Finset Site:=
  ⟨fun B=>B.map e.toEmbedding,fun B=>B.map e.symm.toEmbedding,by intro B; simp [Finset.map_map],by intro B;simp [Finset.map_map]⟩

theorem actualCylinderCoefficientInnerPermutation (e:Site≃Site) (u v:Finset Site→ℂ):
    actualCylinderCoefficientInner u (actualCloudPermutation e v)=
      actualCylinderCoefficientInner (actualCloudPermutation e.symm u) v:=by
  unfold actualCylinderCoefficientInner actualCloudPermutation
  rw [←(actualCylinderCloudEquiv e).tsum_eq]
  apply tsum_congr;intro B
  change star (u (B.map e.toEmbedding))*v ((B.map e.toEmbedding).map e.symm.toEmbedding)=
    star (u (B.map e.toEmbedding))*v B
  simp [Finset.map_map]

theorem actualCylinderCoefficientInnerSubRight (V:Finset Site) (u v w:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0):
    actualCylinderCoefficientInner u (fun B=>v B-w B)=actualCylinderCoefficientInner u v-actualCylinderCoefficientInner u w:=by
  unfold actualCylinderCoefficientInner
  simp_rw [mul_sub]
  exact (actualCylinderCoefficientInnerSummable V u v hU).tsum_sub (actualCylinderCoefficientInnerSummable V u w hU)

theorem actualCylinderCoefficientInnerSubLeft (V W:Finset Site) (u v w:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner (fun B=>u B-v B) w=actualCylinderCoefficientInner u w-actualCylinderCoefficientInner v w:=by
  unfold actualCylinderCoefficientInner
  simp_rw [star_sub,sub_mul]
  exact (actualCylinderCoefficientInnerSummable V u w hU).tsum_sub (actualCylinderCoefficientInnerSummable W v w hV)

#print axioms actualCylinderCoefficientInnerVacancySelfAdjoint
#print axioms actualCylinderCoefficientInnerPermutation
#print axioms actualCylinderCoefficientInnerSubRight
#print axioms actualCylinderCoefficientInnerSubLeft
end
end ASEPTwoPin
