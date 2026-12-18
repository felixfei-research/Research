import FA1FRingCompare
import Mathlib.Data.Int.ModEq
open scoped BigOperators
noncomputable section
namespace FA1FLine
open FA1FFront (End)

private lemma shift_mod_equal (m o i j : ℤ) : (i-o)%m=(j-o)%m ↔ i%m=j%m := by
  change Int.ModEq m (i-o) (j-o) ↔ Int.ModEq m i j
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  rw [show j-o-(i-o)=j-i by ring]

private lemma cyclicRep_mod {m o : ℤ} (hm : 0<m) (i : ℤ) :
    ((cyclicRep m o hm i).val)%m=i%m := by
  apply (shift_mod_equal m o _ _).mp
  change (o+(i-o)%m-o)%m=(i-o)%m
  rw [show o+(i-o)%m-o=(i-o)%m by ring,Int.emod_emod]

private lemma cyclicRep_respects {m o : ℤ} (hm : 0<m) {i j : ℤ} (h : i%m=j%m) :
    cyclicRep m o hm i=cyclicRep m o hm j := by
  apply Subtype.ext
  change o+(i-o)%m=o+(j-o)%m
  rw [(shift_mod_equal m o i j).mpr h]

def cyclicRebase {m : ℤ} (hm : 0<m) (l L : ℤ) :
    (cyclicSites m l : Type) ≃ (cyclicSites m L : Type) where
  toFun a := cyclicRep m L hm a.val
  invFun a := cyclicRep m l hm a.val
  left_inv a := (cyclicRep_respects hm (cyclicRep_mod hm a.val)).trans (cyclicRep_of_mem hm a)
  right_inv a := (cyclicRep_respects hm (cyclicRep_mod hm a.val)).trans (cyclicRep_of_mem hm a)

lemma cyclicLift_rebase {m l L : ℤ} (hm : 0<m) (x : CyclicLayout m l) :
    cyclicLift m L hm (fun a=>x ((cyclicRebase hm l L).symm a))=cyclicLift m l hm x := by
  funext j
  exact congrArg x (cyclicRep_respects hm (cyclicRep_mod hm j))

private lemma cyclicChartRefresh_rebase {m l L : ℤ} (hm : 0<m)
    (i : (cyclicSites m l : Type)) (b : Bool) :
    cyclicChartRefresh m L ((cyclicRebase hm l L i).val,b) =
      cyclicChartRefresh m l (i.val,b) := by
  funext x j
  obtain ⟨h₁,h₂⟩ := mem_cyclicSites.mp i.property
  obtain ⟨H₁,H₂⟩ := mem_cyclicSites.mp (cyclicRebase hm l L i).property
  simp only [cyclicChartRefresh,h₁,h₂,H₁,H₂,true_and]
  have K : (j-L)%m=(((cyclicRebase hm l L i).val)-L)%m ↔ (j-l)%m=(i.val-l)%m :=
    (shift_mod_equal m L _ _).trans ((by rw [show ((cyclicRebase hm l L i).val)%m=i.val%m from cyclicRep_mod hm _] :
      j%m=((cyclicRebase hm l L i).val)%m ↔ j%m=i.val%m).trans (shift_mod_equal m l _ _).symm)
  simp only [K]

private def cyclicRateSummand (q : ℝ) (m l i : ℤ) : End LayoutObs :=
  q • (layoutPullback (cyclicChartRefresh m l (i,true))
        (cyclicChartRefresh_continuous m l (i,true)) - 1) +
  (1-q) • (layoutPullback (cyclicChartRefresh m l (i,false))
        (cyclicChartRefresh_continuous m l (i,false)) - 1)

private lemma cyclicRateSummand_rebase (q : ℝ) {m l L : ℤ} (hm : 0<m)
    (i : (cyclicSites m l : Type)) :
    cyclicRateSummand q m L (cyclicRebase hm l L i).val=cyclicRateSummand q m l i.val := by
  have pair (b : Bool) : layoutPullback (cyclicChartRefresh m L ((cyclicRebase hm l L i).val,b))
      (cyclicChartRefresh_continuous m L ((cyclicRebase hm l L i).val,b)) =
      layoutPullback (cyclicChartRefresh m l (i.val,b))
        (cyclicChartRefresh_continuous m l (i.val,b)) := by
    ext f x
    change f (cyclicChartRefresh m L ((cyclicRebase hm l L i).val,b) x)=
      f (cyclicChartRefresh m l (i.val,b) x)
    rw [cyclicChartRefresh_rebase hm i b]
  simp [cyclicRateSummand,pair]

theorem actual_ring_generator_chart_independent (q : ℝ) {m l L : ℤ} (hm : 0<m) :
    cyclicClockGenerator (fun i : cyclicSites m l=>i.val) q m l =
      cyclicClockGenerator (fun i : cyclicSites m L=>i.val) q m L := by
  rw [cyclicClockGenerator_sum _ (cyclicSites_nonempty hm),cyclicClockGenerator_sum _ (cyclicSites_nonempty hm)]
  change ∑ i ∈ cyclicSites m l,cyclicRateSummand q m l i =
    ∑ i ∈ cyclicSites m L,cyclicRateSummand q m L i
  rw [←Finset.sum_coe_sort (cyclicSites m l),←Finset.sum_coe_sort (cyclicSites m L)]
  rw [←(cyclicRebase hm l L).sum_comp (fun i=>cyclicRateSummand q m L i.val)]
  simp only [cyclicRateSummand_rebase q hm]

theorem actual_ring_law_rebase (q t : ℝ) {m l L : ℤ} (hm : 0<m)
    (f : LayoutObs) (x : CyclicLayout m l) :
    clockExpectation (fun i : cyclicSites m L=>i.val) q t
      (fun tape=>f (cyclicLift m L hm (cyclicFiniteRun hm tape
        (fun a=>x ((cyclicRebase hm l L).symm a))))) =
      clockExpectation (fun i : cyclicSites m l=>i.val) q t
        (fun tape=>f (cyclicLift m l hm (cyclicFiniteRun hm tape x))) := by
  simp_rw [←actual_ring_run_exact hm]
  rw [←cyclicClockExp_word,←cyclicClockExp_word,
    ←actual_ring_generator_chart_independent q hm,cyclicLift_rebase hm x]

#print axioms actual_ring_law_rebase
end FA1FLine
