import ASEPActualPalmTaggedCoefficientAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualOccupiedCylinderSupport (ρ:ℝ) (V:Finset Site) (a:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆insert a V→actualOccupiedBlock ρ a g B=0:=by
  intro B hB
  unfold actualOccupiedBlock
  rw [hG B (fun h=>hB (h.trans (Finset.subset_insert _ _))),actualVacancyCylinderSupport ρ V a g hG B hB]
  simp

theorem actualOccupiedBlockSub (ρ:ℝ) (a:Site) (u v:Finset Site→ℂ):
    actualOccupiedBlock ρ a (fun B=>u B-v B)=fun B=>actualOccupiedBlock ρ a u B-actualOccupiedBlock ρ a v B:=by
  unfold actualOccupiedBlock
  rw [actualVacancyBlockSub]
  funext B;ring

theorem actualCylinderCoefficientInnerOccupiedSelfAdjoint (ρ:ℝ) (a:Site) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualOccupiedBlock ρ a v)=
      actualCylinderCoefficientInner (actualOccupiedBlock ρ a u) v:=by
  unfold actualOccupiedBlock
  rw [actualCylinderCoefficientInnerSubRight V u _ _ hU,
    actualCylinderCoefficientInnerSubLeft V (insert a V) u _ _ hU (actualVacancyCylinderSupport ρ V a u hU),
    actualCylinderCoefficientInnerVacancySelfAdjoint ρ a V W u v hU hV]

def actualBulkDirectedRateBlock (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  actualOccupiedBlock ρ a (actualVacancyBlock ρ b g)

def actualBulkDirectedMarkOperator (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  actualBulkDirectedRateBlock ρ a b (fun B=>actualCloudPermutation (Equiv.swap a b) g B-g B)

theorem actualBulkDirectedRateSupport (ρ:ℝ) (a b:Site) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆insert a (insert b V)→actualBulkDirectedRateBlock ρ a b g B=0:=
  actualOccupiedCylinderSupport ρ (insert b V) a (actualVacancyBlock ρ b g) (actualVacancyCylinderSupport ρ V b g hG)

theorem actualBulkDirectedRateSelfAdjoint (ρ:ℝ) (a b:Site) (hab:a≠b) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualBulkDirectedRateBlock ρ a b v)=
      actualCylinderCoefficientInner (actualBulkDirectedRateBlock ρ a b u) v:=by
  unfold actualBulkDirectedRateBlock
  rw [actualCylinderCoefficientInnerOccupiedSelfAdjoint ρ a V (insert b W) _ _ hU (actualVacancyCylinderSupport ρ W b v hV),
    actualCylinderCoefficientInnerVacancySelfAdjoint ρ b (insert a V) W _ _ (actualOccupiedCylinderSupport ρ V a u hU) hV,
    ←actualOccupiedVacancyCommute ρ a b hab]

theorem actualBulkDirectedRateSub (ρ:ℝ) (a b:Site) (u v:Finset Site→ℂ):
    actualBulkDirectedRateBlock ρ a b (fun B=>u B-v B)=fun B=>actualBulkDirectedRateBlock ρ a b u B-actualBulkDirectedRateBlock ρ a b v B:=by
  unfold actualBulkDirectedRateBlock
  rw [actualVacancyBlockSub,actualOccupiedBlockSub]

theorem actualBulkDirectedRateSwapCovariant (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ):
    actualBulkDirectedRateBlock ρ b a (actualCloudPermutation (Equiv.swap a b) g)=
      actualCloudPermutation (Equiv.swap a b) (actualBulkDirectedRateBlock ρ a b g):=by
  funext B
  unfold actualBulkDirectedRateBlock actualOccupiedBlock
  have h1:=actualVacancyCloudPermutationCovariant ρ (Equiv.swap a b) a g
  have h2:=actualVacancyCloudPermutationCovariant ρ (Equiv.swap a b) b (actualVacancyBlock ρ b g) B
  simp only [Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right] at h1 h2
  rw [funext h1,h2]
  rfl

theorem actualBulkDirectedRateDefect (ρ:ℝ) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ):
    (fun B=>actualBulkDirectedRateBlock ρ b a g B-actualBulkDirectedRateBlock ρ a b g B)=
      fun B=>actualVacancyBlock ρ a g B-actualVacancyBlock ρ b g B:=by
  unfold actualBulkDirectedRateBlock actualOccupiedBlock
  rw [actualVacancyBlockCommute ρ a b hab]
  funext B;ring

theorem actualBulkDirectedMarkAdjointDefect (ρ:ℝ) (a b:Site) (hab:a≠b) (V W:Finset Site)
    (u v:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualBulkDirectedMarkOperator ρ a b v)=
      actualCylinderCoefficientInner (actualBulkDirectedMarkOperator ρ b a u) v+
        actualCylinderCoefficientInner (fun B=>actualVacancyBlock ρ a u B-actualVacancyBlock ρ b u B) v:=by
  let e:=Equiv.swap a b
  let U:=W∪W.map e.toEmbedding
  have hv':∀B,¬B⊆U→(actualCloudPermutation e v B-v B)=0:=by
    intro B h
    rw [actualCylinderPermutationSupport W e v hV B (fun h'=>h (h'.trans Finset.subset_union_right)),
      hV B (fun h'=>h (h'.trans Finset.subset_union_left)),sub_self]
  unfold actualBulkDirectedMarkOperator
  change actualCylinderCoefficientInner u (actualBulkDirectedRateBlock ρ a b (fun B=>actualCloudPermutation e v B-v B))=_
  rw [actualBulkDirectedRateSelfAdjoint ρ a b hab V U _ _ hU hv',
    actualCylinderCoefficientInnerSubRight (insert a (insert b V)) _ _ _ (actualBulkDirectedRateSupport ρ a b V u hU),
    actualCylinderCoefficientInnerPermutation]
  have hsym:e.symm=e:=Equiv.symm_swap _ _
  rw [hsym,←actualBulkDirectedRateSwapCovariant]
  rw [Equiv.swap_comm b a,actualBulkDirectedRateSub]
  rw [actualCylinderCoefficientInnerSubLeft (insert b (insert a (V.map e.toEmbedding))) (insert b (insert a V)) _ _ _
    (actualBulkDirectedRateSupport ρ b a _ _ (actualCylinderPermutationSupport V e u hU)) (actualBulkDirectedRateSupport ρ b a V u hU)]
  rw [←actualBulkDirectedRateDefect ρ a b hab u,
    actualCylinderCoefficientInnerSubLeft (insert b (insert a V)) (insert a (insert b V)) _ _ _
    (actualBulkDirectedRateSupport ρ b a V u hU) (actualBulkDirectedRateSupport ρ a b V u hU)]
  abel

#print axioms actualBulkDirectedRateSelfAdjoint
#print axioms actualBulkDirectedRateSwapCovariant
#print axioms actualBulkDirectedMarkAdjointDefect
end
end ASEPTwoPin
