import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer

abbrev Times (m : ℕ) := Fin m → ℝ

def timeSimplex (m : ℕ) (T : ℝ) : Set (Times m) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo 0 T}

theorem simplex_measurable (m : ℕ) (T : ℝ) : MeasurableSet (timeSimplex m T) := by
  have H : timeSimplex m T =
    (⋂ i : Fin m, ⋂ j : Fin m, if i<j then {x | x i < x j} else univ) ∩
      (⋂ i : Fin m, (fun x : Times m => x i) ⁻¹' Ioo 0 T) := by
    ext x
    simp only [timeSimplex,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage,StrictMono]
    constructor
    · rintro ⟨hm,h⟩
      refine ⟨fun i j => ?_,h⟩
      split
      · exact hm ‹_›
      · exact mem_univ _
    · rintro ⟨hm,h⟩
      exact ⟨fun i j hij => by simpa [hij] using hm i j,h⟩
  rw [H]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun i => measurableSet_Ioo.preimage (measurable_pi_apply i))
  split
  · exact (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  · exact MeasurableSet.univ

theorem fin_set_volume_bound (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    volume (timeSimplex m T) ≤ ENNReal.ofReal T ^ m := by
  have h : timeSimplex m T ⊆ univ.pi (fun _ => Icc 0 T) := fun _ h => by
    simp only [mem_pi,mem_univ,true_implies]
    intro i
    exact ⟨(h.2 i).1.le,(h.2 i).2.le⟩
  refine (measure_mono h).trans_eq ?_
  rw [show (volume : Measure (Times m)) = Measure.pi (fun _ => volume) by rfl,Measure.pi_pi]
  simp [Real.volume_Icc]

theorem last_fun (m : ℕ) (x : Times (m+1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m) x).2 = Fin.init x := by
  funext i
  change x ((Fin.last m).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last]

theorem simplex_last_equiv (m : ℕ) (T : ℝ) (x : Times (m+1)) :
    x ∈ timeSimplex (m+1) T ↔ x (Fin.last m) ∈ Ioo 0 T ∧ Fin.init x ∈ timeSimplex m (x (Fin.last m)) := by
  constructor
  · intro h
    refine ⟨h.2 _,⟨fun i j hij => h.1 (by exact Fin.castSucc_lt_castSucc_iff.mpr hij),fun i => ?_⟩⟩
    exact ⟨(h.2 i.castSucc).1,h.1 (Fin.castSucc_lt_last i)⟩
  · rintro ⟨hl,hh⟩
    refine ⟨?_,?_⟩
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last j with ⟨k,rfl⟩|rfl
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨l,rfl⟩|rfl
        · exact hh.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
        · exact False.elim (not_lt_of_ge (Fin.castSucc_lt_last k).le hij)
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩|rfl
        · exact (hh.2 k).2
        · exact False.elim (lt_irrefl _ hij)
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩|rfl
      · exact ⟨(hh.2 k).1,(hh.2 k).2.trans hl.2⟩
      · exact hl

end BoseTransfer
