import AABRankReplay
open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid

abbrev RankTape (k : ℕ) := Perm k × Times k
def rankTapeLaw (k : ℕ) : Measure (RankTape k) := (rankLaw k).prod (clockLaw k)
instance (k : ℕ) : IsProbabilityMeasure (rankLaw k) := by unfold rankLaw; infer_instance
instance (k : ℕ) : IsProbabilityMeasure (rankTapeLaw k) := by unfold rankTapeLaw; infer_instance

def scheduledRaw (E : Type*) [Fintype E] (p : Times (Fintype.card E) × RankTape (Fintype.card E)) :
    OfferSample E := decode E ((p.2.1,p.1),p.2.2)

theorem scheduledRaw_preserving (E : Type*) [Fintype E] :
    MeasurePreserving (scheduledRaw E)
      ((sortedLaw (Fintype.card E)).prod (rankTapeLaw (Fintype.card E))) (genuineMarkedArrival E) := by
  let k := Fintype.card E
  let F (p : Times k × RankTape k) : Encoded k := ((p.2.1,p.1),p.2.2)
  have hA := (measurePreserving_prodAssoc (sortedLaw k) (rankLaw k) (clockLaw k)).symm
      MeasurableEquiv.prodAssoc
  have hB := (MeasureTheory.Measure.measurePreserving_swap (μ := sortedLaw k) (ν := rankLaw k)).prod
    (MeasurePreserving.id (clockLaw k))
  have hF : MeasurePreserving F ((sortedLaw k).prod (rankTapeLaw k)) (encodedLaw k) :=
    hB.comp hA
  have hD : MeasurePreserving (decode E) (encodedLaw k) (genuineMarkedArrival E) :=
    ⟨decode_measurable E, decode_law E⟩
  exact hD.comp hF

def canonical {k : ℕ} (i : Fin k) : ℝ := ((i.val:ℝ)+1)/((k:ℝ)+1)
theorem canonical_strict (k : ℕ) : StrictMono (canonical (k:=k)) := by
  intro i j hij
  unfold canonical
  apply div_lt_div_of_pos_right _ (by positivity)
  have hh : (i.val:ℝ) < j.val := by exact_mod_cast hij
  linarith
theorem canonical_le_one {k : ℕ} (i : Fin k) : canonical i ≤ 1 := by
  unfold canonical
  apply (div_le_one (by positivity)).mpr
  have hh : (i.val:ℝ) ≤ k := by exact_mod_cast i.isLt.le
  linarith

theorem sorted_bounded (k : ℕ) : ∀ᵐ x ∂sortedLaw k, ∀ i, x i ≤ 1 := by
  have hm : MeasurableSet {x : Times k | ∀ i, x i ≤ 1} := by
    rw [show {x : Times k | ∀ i, x i ≤ 1} = ⋂ i, {x | x i ≤ 1} by ext x; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  apply (ae_map_iff (sorted_measurable k).aemeasurable hm).mpr
  have h0 (i : Fin k) : ∀ᵐ x ∂clockLaw k, x i ≤ 1 :=
    ((measurePreserving_eval (fun _ : Fin k => unitUniform) i).quasiMeasurePreserving.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1)))).mono
        (fun _ h => h.2)
  filter_upwards [ae_all_iff.mpr h0] with x hx i
  exact hx (rank x i)
#print axioms scheduledRaw_preserving
end AABRank
