import BoseTimeShuffle

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoseTransfer

theorem ae_times_injective (n : ℕ) : ∀ᵐ x : Times n ∂volume, Function.Injective x := by
  have h (i j : Fin n) : ∀ᵐ x : Times n ∂volume, i ≠ j → x i ≠ x j := by
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by
      intro h0
      subst n
      exact Fin.elim0 i)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
    have hP : MeasurePreserving e (volume : Measure (Times (m+1)))
        ((volume : Measure ℝ).prod (volume : Measure (Times m))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm h)
    have H : ∀ᵐ q : ℝ × Times m ∂((volume : Measure ℝ).prod (volume : Measure (Times m))),
        q.1 ≠ q.2 k := by
      have hm : MeasurableSet {q : ℝ × Times m | q.1 ≠ q.2 k} :=
        show MeasurableSet ({q : ℝ × Times m | q.1 = q.2 k}ᶜ) from
          (measurableSet_eq_fun measurable_fst (show Measurable (fun q : ℝ × Times m => q.2 k) from
            (measurable_pi_apply (X := fun _ : Fin m => ℝ) k).comp measurable_snd)).compl
      rw [Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
      apply Filter.Eventually.of_forall
      intro y
      rw [ae_iff]
      simp
    rw [← hP.map_eq, e.measurableEmbedding.ae_map_iff] at H
    filter_upwards [H] with x hx _
    change x i ≠ x (i.succAbove k) at hx
    rwa [hk] at hx
  rw [show (fun x : Times n => Function.Injective x) =
      (fun x => ∀ i j : Fin n, i ≠ j → x i ≠ x j) by
        funext x
        exact propext (by exact ⟨fun h i j hn he => hn (h he), fun h i j he => Classical.byContradiction fun hn => h i j hn he⟩)]
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h i j

end BoseTransfer
