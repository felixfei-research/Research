import BoseActualCharge
import BoseActualTransferPairing

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
open Classical

theorem empty_bose_history_mass : bondMeasure {emptyBoseBondHistory} = 1 := by
  let s := emptyBoseBondHistory.1
  have hS : bondSector s = {emptyBoseBondHistory} := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      rw [Set.mem_singleton_iff]
      change (⟨s,v⟩ : BondHistory) = ⟨s,emptyBoseBondHistory.2⟩
      exact congrArg (fun u : Times s.1 => (⟨s,u⟩ : BondHistory)) (funext fun i => Fin.elim0 i)
    · rintro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨emptyBoseBondHistory.2,rfl⟩
  have he := bondMeasure_restrict_sector s
  rw [hS] at he
  have he' := congrArg (fun m : Measure BondHistory => m univ) he
  dsimp only at he'
  rw [Measure.restrict_apply_univ,Measure.map_apply (measurable_history_mk _)
    MeasurableSet.univ,Set.preimage_univ] at he'
  rw [he',sectorMeasure,Measure.restrict_apply_univ]
  have hs : timeSimplex 0 1 = Set.univ := by
    ext x
    simp [timeSimplex,StrictMono]
  change (volume : Measure (Times 0)) (timeSimplex 0 1) = 1
  rw [hs,volume_pi]
  rw [Measure.pi_univ]
  simp

theorem empty_bose_history_charge : historyCharge emptyBoseBondHistory = 0 := by
  simp [historyCharge,emptyBoseBondHistory]

theorem historyCharge_measurable : Measurable historyCharge := by
  intro a ha
  have he : historyCharge ⁻¹' a = ⋃ s : MarkShape, if (∑ i, markCharge (s.2 i)) ∈ a then
      bondSector s else ∅ := by
    ext x
    constructor
    · intro hx
      apply mem_iUnion.mpr
      exact ⟨x.1,by simpa [show (∑ i, markCharge (x.1.2 i)) ∈ a from hx] using
        (bondSector_iff x.1 x).mpr rfl⟩
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      split at hs
      · rename_i h
        have he := (bondSector_iff s x).mp hs
        change (∑ i, markCharge (x.1.2 i)) ∈ a
        rw [he]
        exact h
      · exact False.elim hs
  rw [he]
  exact MeasurableSet.iUnion fun s => by
    split
    · exact bondSector_measurable s
    · exact MeasurableSet.empty

theorem actual_pair_chronology_ae :
    ∀ᵐ z : BondHistory × BondHistory ∂(bondMeasure.prod bondMeasure),
      Function.Injective (joinTimes z.1 z.2) := by
  rw [bondMeasure,Measure.prod_sum,Measure.ae_sum_iff]
  rintro ⟨s,t⟩
  rw [Measure.map_prod_map _ _ (measurable_history_mk _) (measurable_history_mk _)]
  apply ((pairEmbedding s t).ae_map_iff).mpr
  change ∀ᵐ x : Times s.1 × Times t.1 ∂((sectorMeasure s).prod (sectorMeasure t)),
    Function.Injective (joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩)
  unfold sectorMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_of_ae (ae_join_injective s t)

theorem actual_history_sector_support_ae (β U μ J : ℝ) (hβJ : 0 < β*J) :
    ∀ᵐ z : BondHistory × BondHistory ∂(bondMeasure.prod bondMeasure),
      0 < infiniteBondKernel β U μ J z.1 z.2 ↔ historyCharge z.1 = historyCharge z.2 := by
  filter_upwards [actual_pair_chronology_ae] with z hz
  exact physical_uncut_sector_support β U μ J hβJ z.1 z.2 hz

#print axioms empty_bose_history_mass
#print axioms actual_history_sector_support_ae
end BoseTransfer
