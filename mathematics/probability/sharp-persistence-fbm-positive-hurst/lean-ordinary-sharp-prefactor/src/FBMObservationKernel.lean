import FBMTransition

/-!
The actual observed Lamperti scalar is a fixed coordinate-coefficient
vector in the two-slow/countable-fast realized frame at every time.
This is a statement in the deterministic driver Hilbert space, not an
assumption that an infinite Gaussian sample is an ℓ² sequence. The
weighted κ-square estimate is also retained for a.s. natural-order
sample readback of the printed observation.
-/

noncomputable section
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

theorem printed_kappa_sq_le (H : PositiveHurst) (i : Bool) (n : ℕ) :
    (kappa H.h i n)^2 ≤ slowMass H.h i * binomTail H.h n := by
  have hr := paper_rate_slow_pos H i
  have hf := paper_rate_fast_pos H n
  have hw : 0 ≤ slowMass H.h i * binomTail H.h n :=
    mul_nonneg (paper_slowMass_pos H i).le (binomTail_pos_of_hurst H.h H.hhalf H.hone n).le
  rw [kappa,div_pow,paper_coupling_sq]
  apply (div_le_iff₀ (sq_pos_of_pos (add_pos hr hf))).2
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg hr.le hf.le,sq_nonneg (slowRate H.h i)]) hw

theorem printed_kappa_sq_summable (H : PositiveHurst) (i : Bool) :
    Summable (fun n ↦ (kappa H.h i n)^2) :=
  Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (printed_kappa_sq_le H i)
    ((summable_binomTail H.h H.hhalf H.hone).mul_left _)

theorem printed_kappa_sq_weighted_summable (H : PositiveHurst) (i : Bool) :
    Summable (fun n : ℕ ↦ ((n : ℝ)+1)*(kappa H.h i n)^2) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (add_nonneg (Nat.cast_nonneg n) zero_le_one) (sq_nonneg _)) (fun n ↦ ?_)
    ((paper_summable_lambda H).mul_left (slowMass H.h i))
  have hRate : (n : ℝ)+1 ≤ fastRate H.h n := by
    unfold fastRate
    linarith [H.hone]
  calc
    _ ≤ fastRate H.h n*(kappa H.h i n)^2 :=
      mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
    _ ≤ fastRate H.h n*(slowMass H.h i*binomTail H.h n) :=
      mul_le_mul_of_nonneg_left (printed_kappa_sq_le H i n) (paper_rate_fast_pos H n).le
    _ = _ := by ring

def printedFastCoordRow (H : PositiveHurst) (i : Bool) : LatentCoordinate → ℝ
  | .inl _ => 0
  | .inr k => if k.1 = i then kappa H.h i k.2 else 0

private theorem printedFastCoord_mem (H : PositiveHurst) (i : Bool) :
    Memℓp (printedFastCoordRow H i) 2 := by
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp only [h2,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have hL : Summable (fun j : Bool ↦ (printedFastCoordRow H i (.inl j))^2) := by
    simp only [printedFastCoordRow,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact summable_zero
  have hR : Summable (fun k : Channel ↦ (printedFastCoordRow H i (.inr k))^2) := by
    refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2 ⟨?_,?_⟩
    · intro j
      by_cases h : j = i
      · simpa [printedFastCoordRow,h] using printed_kappa_sq_summable H i
      · simpa [printedFastCoordRow,h] using (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
    · exact summable_of_finite_support (Set.toFinite _)
  exact (HasSum.sum (f := fun k ↦ (printedFastCoordRow H i k)^2) hL.hasSum hR.hasSum).summable

def printedFastCoordCoeff (H : PositiveHurst) (i : Bool) : LatentCoeff :=
  ⟨printedFastCoordRow H i,printedFastCoord_mem H i⟩

private theorem paperFast_norm_eq_one (H : PositiveHurst) (n : ℕ) (t : ℝ) :
    ‖paperFast H n t‖ = 1 := by
  have he : ‖paperFast H n t‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,paperFast,inner_fastVector (paper_rate_fast_pos H n) le_rfl]
    simp
  exact (sq_eq_sq₀ (norm_nonneg (paperFast H n t)) zero_le_one).1 (by simpa using he)

def printedFastObservedVector (H : PositiveHurst) (i : Bool) (t : ℝ) : WhiteChannels :=
  blockVector i (fun n ↦ kappa H.h i n • paperFast H n t) (by
    simpa only [norm_smul,Real.norm_eq_abs,paperFast_norm_eq_one,mul_one,sq_abs] using
      printed_kappa_sq_summable H i)

private def driverCoordEval (k : Channel) : WhiteChannels →L[ℝ] WhiteTime := by
  let e : WhiteChannels →ₗ[ℝ] WhiteTime :=
    ⟨⟨fun x ↦ x k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact e.mkContinuous 1 (fun x ↦ by
    change ‖x k‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x k)

theorem stateFrame_printedFast (H : PositiveHurst) (i : Bool) (t : ℝ) :
    stateFrame H t (printedFastCoordCoeff H i) = printedFastObservedVector H i t := by
  let q := printedFastCoordCoeff H i
  let F := stateFrame H t
  apply lp.ext
  funext k
  let E := driverCoordEval k
  have hL : HasSum (fun j ↦ lp.single 2 j (q j)) q :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) q
  have hS : HasSum (fun j ↦ E (F (lp.single 2 j (q j)))) (E (F q)) :=
    (E.comp F.toContinuousLinearMap).hasSum hL
  have hS' (j : LatentCoordinate) :
      E (F (lp.single 2 j (q j))) =
        if j = .inr k then blockRow i (fun n ↦ kappa H.h i n • paperFast H n t) k else 0 := by
    have hsingle : lp.single 2 j (q j) = q j • (lp.single 2 j (1 : ℝ) : LatentCoeff) := by
      rw [← lp.single_smul]
      simp
    rw [hsingle,map_smul,show F (lp.single 2 j (1 : ℝ)) = latentVector H t j from stateFrame_single H t j,
      map_smul]
    rcases j with j|j
    · change (0 : ℝ) • _ = _
      simp
    · rcases j with ⟨e,n⟩
      rcases k with ⟨d,m⟩
      change (if e = i then kappa H.h i n else 0) • (lp.single 2 (e,n) (paperFast H n t) : WhiteChannels) (d,m) = _
      by_cases h : (e,n) = (d,m)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        by_cases h : e = i <;>
          simp [blockRow,h,lp.coeFn_single,Pi.single_eq_same]
      · simp [h,Ne.symm h,lp.coeFn_single,Pi.single_eq_of_ne]
  have hQ : HasSum (fun j ↦ E (F (lp.single 2 j (q j))))
      (blockRow i (fun n ↦ kappa H.h i n • paperFast H n t) k) := by
    rw [funext hS']
    exact hasSum_ite_eq (Sum.inr k : LatentCoordinate) _
  exact hS.unique hQ

theorem aggregateSlow_written_whitened (H : PositiveHurst) (i : Bool) (t : ℝ) :
    aggregateSlow H i t =
      sigma H.h i • aggregateU H i t + printedFastObservedVector H i t := by
  have hσ := (paper_sigma_pos H i).ne'
  rw [aggregateU,smul_smul,one_div,mul_inv_cancel₀ hσ,one_smul]
  apply lp.ext
  funext k
  by_cases h : k.1 = i
  · simp only [aggregateSlow,printedFastObservedVector,blockVector_apply,lp.coeFn_add,
      Pi.add_apply,blockRow,h,if_true]
    change paperSlow H i k.2 t =
      paperResidual H i k.2 t + kappa H.h i k.2 • paperFast H k.2 t
    simp [paperSlow,paperResidual,paperFast,residualVector,kappa]
  · simp [aggregateSlow,printedFastObservedVector,blockRow,h]

def printedObservationCoeff (H : PositiveHurst) : LatentCoeff :=
  ((sigma H.h true • (lp.single 2 (.inl true) (1 : ℝ) : LatentCoeff) + printedFastCoordCoeff H true) +
    (sigma H.h false • (lp.single 2 (.inl false) (1 : ℝ) : LatentCoeff) + printedFastCoordCoeff H false))

theorem printedObservation_in_actual_stateFrame (H : PositiveHurst) (t : ℝ) :
    stateFrame H t (printedObservationCoeff H) = aggregateX H t := by
  simp only [printedObservationCoeff,map_add,map_smul,stateFrame_single,latentVector,
    stateFrame_printedFast,aggregateX]
  rw [← aggregateSlow_written_whitened,← aggregateSlow_written_whitened]

#print axioms printed_kappa_sq_weighted_summable
#print axioms printedObservation_in_actual_stateFrame

end PositiveHurstFBM
