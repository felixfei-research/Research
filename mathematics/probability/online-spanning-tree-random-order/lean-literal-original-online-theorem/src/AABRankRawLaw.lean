import AABRankClockLaw
open MeasureTheory ProbabilityTheory Set Function Finset Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid

theorem unit_pi_product_integral (k : ℕ) (f : Fin k → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂clockLaw k) = ∏ i, ∫⁻ y, f i y ∂unitUniform := by
  induction k with
  | zero => simp
  | succ k ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => unitUniform) 0
    let F (p : ℝ × Times k) := f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)
    have hF : Measurable F := (hf 0).comp measurable_fst |>.mul
      (Finset.measurable_prod _ fun i _ => (hf i.succ).comp ((measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : ℝ × Times k → Times k))))
    have H (x : Times (k+1)) : F (E x) = ∏ i, f i (x i) := by
      rw [Fin.prod_univ_succ]; rfl
    change MeasurePreserving E (clockLaw (k+1)) (unitUniform.prod (clockLaw k)) at he
    simp_rw [← H]
    rw [← lintegral_map hF he.measurable, he.map_eq]
    let g (x : Times k) := ∏ i, f i.succ (x i)
    have hg : Measurable g := Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    change (∫⁻ p : ℝ × Times k, f 0 p.1 * g p.2 ∂unitUniform.prod (clockLaw k)) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    unfold g
    rw [ih (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

def zipRaw {k : ℕ} (z : Times k × Times k) : OfferSample (Fin k) :=
  fun i => (z.1 i,z.2 i)

theorem zipRaw_measurable (k : ℕ) : Measurable (zipRaw (k:=k)) :=
  measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd)

theorem zipRaw_law (k : ℕ) :
    ((clockLaw k).prod (clockLaw k)).map zipRaw = genuineMarkedArrival (Fin k) := by
  symm
  unfold genuineMarkedArrival
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply (zipRaw_measurable k) (MeasurableSet.univ_pi hS),
    Measure.prod_apply ((zipRaw_measurable k) (MeasurableSet.univ_pi hS))]
  let sectionMass (i : Fin k) (x : ℝ) := unitUniform (Prod.mk x ⁻¹' S i)
  have hmeas (i : Fin k) : Measurable (sectionMass i) := measurable_measure_prodMk_left (hS i)
  have hh (x : Times k) : Prod.mk x ⁻¹' (zipRaw ⁻¹' Set.univ.pi S) =
      Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' S i) := by ext y; simp [zipRaw]
  simp_rw [hh]
  change (∫⁻ x, (Measure.pi (fun _ : Fin k => unitUniform))
      (Set.univ.pi (fun i => Prod.mk (x i) ⁻¹' S i)) ∂clockLaw k) = _
  simp_rw [Measure.pi_pi]
  rw [unit_pi_product_integral k sectionMass hmeas]
  apply Finset.prod_congr rfl
  intro i _
  rw [offerLaw, Measure.prod_apply (hS i)]

theorem strict_sorted_ae (k : ℕ) : ∀ᵐ s ∂sortedLaw k, StrictMono s := by
  have hS : MeasurableSet (chamber (1 : Perm k)) := chamber_measurable _
  apply (ae_map_iff (sorted_measurable k).aemeasurable hS).mpr
  filter_upwards [clock_no_ties k] with t ht
  exact (rank_eq_chamber ht (rank t)).mp rfl
#print axioms zipRaw_law
end AABRank
