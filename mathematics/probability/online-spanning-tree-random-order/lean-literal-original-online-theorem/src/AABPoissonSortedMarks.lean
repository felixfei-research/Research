import AABPoissonGapProductLaw
import Mathlib.Data.Fin.Tuple.Sort
open MeasureTheory ProbabilityTheory Set Function Finset
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem iid_clock_no_ties {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : X → ℝ} (hc : Measurable c) [NoAtoms (μ.map c)] (m : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin m => μ), Injective (c ∘ z) := by
  let P := Measure.pi (fun _ : Fin m => μ)
  let v (i : Fin m) (p : Fin m→X) := c (p i)
  have hm (i : Fin m) : Measurable (v i) := hc.comp (measurable_pi_apply i)
  have hh (i : Fin m) : P.map (v i) = μ.map c := by
    change P.map (c ∘ fun p => p i) = _
    rw [← Measure.map_map hc (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin m => μ) i).map_eq]
  have I : iIndepFun v P := iIndepFun_pi (μ:=fun _ : Fin m => μ) (fun _ => hc.aemeasurable)
  have H (i j : Fin m) (hij : i≠j) : ∀ᵐ p ∂P, v i p ≠ v j p := by
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable).mp
      (I.indepFun hij)
    rw [hh,hh] at hmap
    have hset : MeasurableSet {z : ℝ×ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    apply (ae_map_iff ((hm i).prodMk (hm j)).aemeasurable hset).mp
    rw [hmap]
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    exact ae_of_all _ fun x => by
      apply ae_iff.mpr
      simpa [Set.setOf_mem_eq] using (measure_singleton (μ:=μ.map c) x)
  have HG : ∀ᵐ p ∂P, ∀ i j : Fin m, i≠j → v i p ≠ v j p := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact ae_of_all _ (fun _ H => (H hij).elim)
    · exact (H i j hij).mono (fun _ h _ => h)
  exact HG.mono fun p hp i j he => not_ne_iff.mp (fun hn => hp i j hn he)

/-- For symmetric observables, sorting the times of the iid marked points
restricts to the strict simplex and gives the factorial multiplier.
The permutation acts on the entire time–mark pair, not on times alone. -/
theorem iid_marked_order_factorial {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {c : X → ℝ} (hc : Measurable c) [NoAtoms (μ.map c)]
    (m : ℕ) (g : (Fin m → X) → ℝ≥0∞) (hg : Measurable g)
    (hsym : ∀ (σ : Equiv.Perm (Fin m)) z, g (z ∘ σ) = g z) :
    (∫⁻ z,g z ∂Measure.pi (fun _ : Fin m => μ)) =
      (m.factorial : ℝ≥0∞) * ∫⁻ z in {z : Fin m→X | StrictMono (c ∘ z)}, g z
        ∂Measure.pi (fun _ : Fin m => μ) := by
  let P := Measure.pi (fun _ : Fin m => μ)
  let S (σ : Equiv.Perm (Fin m)) : Set (Fin m→X) := {z | StrictMono (c ∘ z ∘ σ)}
  have hm (σ : Equiv.Perm (Fin m)) : MeasurableSet (S σ) := by
    have E : S σ = ⋂ i : Fin m, ⋂ j : Fin m, if i<j then
        {z | c (z (σ i)) < c (z (σ j))} else Set.univ := by
      ext z; simp only [S,Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro h i j
        split
        · exact h ‹_›
        · exact Set.mem_univ _
      · intro h i j hij
        simpa [hij] using h i j
    rw [E]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    split
    · exact measurableSet_lt (hc.comp (measurable_pi_apply _)) (hc.comp (measurable_pi_apply _))
    · exact MeasurableSet.univ
  have hd : Pairwise (Disjoint on S) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro z hσ hτ
    have h₁ : StrictMono ((c ∘ z) ∘ σ) := hσ
    have h₂ : StrictMono ((c ∘ z) ∘ τ) := hτ
    have hi : Injective (c ∘ z) := by
      intro i j hi
      have H : σ.symm i = σ.symm j := h₁.injective (by simpa [Function.comp_def] using hi)
      exact σ.symm.injective H
    have E := Tuple.unique_monotone h₁.monotone h₂.monotone
    exact hστ (Equiv.ext (fun i => hi (congrFun E i)))
  have ha : ∀ᵐ z ∂P, z ∈ ⋃ σ, S σ := (iid_clock_no_ties μ hc m).mono (fun z h =>
    Set.mem_iUnion.mpr ⟨Tuple.sort (c ∘ z),
      (Tuple.monotone_sort (c ∘ z)).strictMono_of_injective (h.comp (Tuple.sort (c ∘ z)).injective)⟩)
  have he (σ : Equiv.Perm (Fin m)) :
      (∫⁻ z in S σ,g z ∂P) = ∫⁻ z in S 1,g z ∂P := by
    let R := MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) σ.symm
    have H : MeasurePreserving R P P := measurePreserving_piCongrLeft
      (fun _ : Fin m => μ) σ.symm
    have hR (z : Fin m→X) : R z = z ∘ σ := by
      funext i
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => X) σ.symm z (σ i)
      simpa only [Equiv.symm_apply_apply,Function.comp_def,R] using h
    have hS : R ⁻¹' S 1 = S σ := by
      ext z
      change StrictMono (c ∘ R z ∘ (1 : Equiv.Perm (Fin m))) ↔ StrictMono (c ∘ z ∘ σ)
      rw [hR]
      rfl
    calc
      _ = ∫⁻ z, ((S 1).indicator g) (R z) ∂P := by
        rw [← hS, ← lintegral_indicator (H.measurable (hm 1))]
        apply lintegral_congr
        intro z
        by_cases hz : R z ∈ S 1
        · rw [Set.indicator_of_mem (show z ∈ R ⁻¹' S 1 from hz),Set.indicator_of_mem hz,hR,hsym]
        · rw [Set.indicator_of_notMem (show z ∉ R ⁻¹' S 1 from hz),Set.indicator_of_notMem hz]
      _ = _ := by
        rw [← lintegral_map (hg.indicator (hm 1)) H.measurable,H.map_eq,lintegral_indicator (hm 1)]
  have hfull : P.restrict (⋃ σ, S σ) = P := Measure.restrict_eq_self_of_ae_mem ha
  change (∫⁻ z,g z ∂P) = _ * ∫⁻ z in S 1,g z ∂P
  nth_rw 1 [← hfull]
  rw [lintegral_iUnion hm hd, tsum_fintype]
  simp_rw [he]
  simp [Fintype.card_perm]

#print axioms iid_marked_order_factorial
end AABFluid
