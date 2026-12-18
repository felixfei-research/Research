import LyonsCountableDetector
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
namespace LyonsTransport
open Filter Set MeasureTheory
open scoped Topology BigOperators
variable {d : ℕ}
abbrev WordValues (d : ℕ) := List (Fin d) → ℝ

theorem measurableSet_entireProjective : MeasurableSet {q : WordValues d | entireProjective q} := by
  let a (R : ℕ) (n : ℕ) (q : WordValues d) : ℝ :=
    (∑ w : Fin n → Fin d, ‖q (List.ofFn w)‖) * (R:ℝ)^n
  have ha (R n : ℕ) : Measurable (a R n) := by
    unfold a
    apply Measurable.mul_const
    exact Finset.measurable_sum _ fun w _ => (measurable_pi_apply (List.ofFn w)).norm
  have hn (R n : ℕ) (q : WordValues d) : 0≤a R n q := by unfold a; positivity
  have H (q : WordValues d) : entireProjective q ↔
      ∀ R : ℕ, ∃ C : ℕ, ∀ N : ℕ, (∑ n ∈ Finset.range N, a R n q)≤C := by
    rw [entireProjective_iff]
    constructor
    · intro h R
      have S := h (R:ℝ) (Nat.cast_nonneg _)
      obtain ⟨C,hC⟩ := exists_nat_gt (∑' n, a R n q)
      exact ⟨C,fun N => (S.sum_le_tsum _ (fun n _ => hn R n q)).trans hC.le⟩
    · intro h R hR
      obtain ⟨r,hr⟩ := exists_nat_gt R
      obtain ⟨C,hC⟩ := h r
      have hs := summable_of_sum_range_le (fun n => hn r n q) hC
      exact hs.of_nonneg_of_le (fun n => by positivity) (fun n => by
        unfold a
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hr.le _) (by positivity))
  rw [show {q : WordValues d | entireProjective q} =
      ⋂ R : ℕ, ⋃ C : ℕ, ⋂ N : ℕ, {q | (∑ n ∈ Finset.range N, a R n q)≤(C:ℝ)} by
    ext q; simpa using H q]
  apply MeasurableSet.iInter
  intro r
  apply MeasurableSet.iUnion
  intro c
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_le (Finset.measurable_sum _ fun i _ => ha r i) measurable_const

theorem measurableSet_groupLike : MeasurableSet {q : WordValues d | SignatureShuffle.GroupLike q} := by
  have h (l : List (List (Fin d))) : Measurable (fun q : WordValues d => (l.map q).sum) := by
    induction l with
    | nil => exact measurable_const
    | cons a w ih => exact (measurable_pi_apply a).add ih
  rw [show {q : WordValues d | SignatureShuffle.GroupLike q} =
      ({q : WordValues d | q []=1} ∩
      ⋂ u : List (Fin d), ⋂ v : List (Fin d),
        {q : WordValues d | q u*q v=((SignatureShuffle.shuffles u v).map q).sum}) by
    ext q; simp [SignatureShuffle.GroupLike]]
  exact (measurableSet_eq_fun (measurable_pi_apply []) measurable_const).inter
    (MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply u).mul (measurable_pi_apply v)) (h _))

instance : StandardBorelSpace (SignatureState d) :=
  (measurableSet_entireProjective.inter measurableSet_groupLike).standardBorel

theorem detector_measurableEmbedding :
    MeasurableEmbedding (fun q : SignatureState d => detectors q.val) :=
  measurable_detectors.measurableEmbedding (fun q t h => Subtype.ext
    (detectors_inj _ _ q.property.1 t.property.1 h))

theorem law_eq_of_detector_law_eq {μ ν : Measure (SignatureState d)}
    (h : Measure.map (fun q : SignatureState d => detectors q.val) μ =
      Measure.map (fun q : SignatureState d => detectors q.val) ν) : μ=ν := by
  apply Measure.ext
  intro S hS
  let f := fun q : SignatureState d => detectors q.val
  have he := detector_measurableEmbedding (d:=d)
  have hval := congrArg (fun μ : Measure ((List (Fin d) × ℕ)→ℂ) => μ (f '' S)) h
  change (Measure.map f μ) (f '' S) = (Measure.map f ν) (f '' S) at hval
  rw [he.map_apply _ _,he.map_apply _ _,Set.preimage_image_eq S he.injective] at hval
  exact hval

#print axioms law_eq_of_detector_law_eq
end LyonsTransport
