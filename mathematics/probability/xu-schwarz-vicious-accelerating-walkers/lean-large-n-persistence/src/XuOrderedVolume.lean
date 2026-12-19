import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
open MeasureTheory Set Function
open scoped ENNReal BigOperators
namespace XuLargeN

def orderedBox {l : ℕ} (R : ℝ) (e : Equiv.Perm (Fin l)) : Set (Fin l → ℝ) :=
  {x | (∀ i, x i ∈ Icc (-R) R) ∧ StrictMono (x ∘ e)}

theorem measurable_orderedBox {l : ℕ} (R : ℝ) (e : Equiv.Perm (Fin l)) :
    MeasurableSet (orderedBox R e) := by
  have h : orderedBox R e = (⋂ i : Fin l, (fun x : Fin l → ℝ => x i) ⁻¹' Icc (-R) R) ∩
      (⋂ i : Fin l, ⋂ j : Fin l, if i < j then {x : Fin l → ℝ | x (e i) < x (e j)} else univ) := by
    ext x
    simp only [orderedBox, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro h i j
      split_ifs with hij
      · exact h hij
      · exact mem_univ _
    · intro h i j hij
      simpa [hij] using h i j
  rw [h]
  refine (MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Icc)).inter ?_
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact measurableSet_lt (measurable_pi_apply (e i)) (measurable_pi_apply (e j))
  · exact MeasurableSet.univ

theorem orderedBox_pairwise {l : ℕ} (R : ℝ) :
    Pairwise (Disjoint on (orderedBox (l := l) R)) := by
  intro e f hef
  apply disjoint_left.mpr
  intro x hx hy
  have hm : StrictMono (fun i : Fin l => e.symm (f i)) := by
    intro i j hij
    apply (hx.2.lt_iff_lt).1
    simpa [Function.comp_def] using hy.2 hij
  have hid (i : Fin l) : e.symm (f i) = i :=
    le_antisymm (hm.le_id i) (hm.id_le i)
  apply hef
  apply Equiv.ext; intro i
  simpa using (congrArg e (hid i)).symm

theorem orderedBox_perm_volume {l : ℕ} (R : ℝ) (e : Equiv.Perm (Fin l)) :
    volume (orderedBox R e) = volume (orderedBox R (Equiv.refl (Fin l))) := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℝ) e.symm
  have hF : MeasurePreserving F volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℝ) e.symm
  have hpre : F ⁻¹' orderedBox R (Equiv.refl (Fin l)) = orderedBox R e := by
    ext x
    change (∀ i, F x i ∈ Icc (-R) R) ∧ StrictMono (F x) ↔
      (∀ i, x i ∈ Icc (-R) R) ∧ StrictMono (x ∘ e)
    have hc (i : Fin l) : F x i = x (e i) := by simp [F, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i => by simpa [hc] using h₁ (e.symm i),
        fun i j hij => by simpa [hc,Function.comp_def] using h₂ hij⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i => by simpa [hc] using h₁ (e i),
        fun i j hij => by simpa [hc,Function.comp_def] using h₂ hij⟩
  rw [← hpre, hF.measure_preimage (measurable_orderedBox R _).nullMeasurableSet]

theorem orderedBox_factorial_volume_bound (l : ℕ) (R : ℝ) :
    (l.factorial : ℝ≥0∞) * volume (orderedBox R (Equiv.refl (Fin l)))
      ≤ ENNReal.ofReal (2*R)^l := by
  classical
  have hsub : (⋃ e : Equiv.Perm (Fin l), orderedBox R e) ⊆
      (univ : Set (Fin l)).pi (fun _ => Icc (-R) R) := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨e,he⟩
    exact mem_univ_pi.mpr he.1
  have h := measure_mono (μ := (volume : Measure (Fin l → ℝ))) hsub
  rw [measure_iUnion (orderedBox_pairwise R) (measurable_orderedBox R), volume_pi_pi] at h
  simp_rw [orderedBox_perm_volume R, Real.volume_Icc, sub_neg_eq_add] at h
  simpa [tsum_fintype, Fintype.card_perm, two_mul, nsmul_eq_mul] using h

end XuLargeN
