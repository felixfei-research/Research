import AABPoissonJanossyDensity
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped ENNReal BigOperators NNReal
noncomputable section
namespace AABFluid
open Classical

theorem arrivalCumulative_bijective (k : ℕ) :
    Function.Bijective (arrivalCumulative (k:=k)) := by
  rw [← arrivalCumulative_matrix]
  change Function.Bijective (arrivalCumulativeMatrix k).mulVec
  have hu : IsUnit (arrivalCumulativeMatrix k) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [arrivalCumulative_matrix_det])
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

theorem arrivalCumulative_zero {k : ℕ} (x : Fin (k+1) → ℝ) :
    arrivalCumulative x 0 = x 0 := by
  classical
  unfold arrivalCumulative
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    exact if_neg (fun h => hj (le_antisymm h (Fin.zero_le _)))
  · simp

theorem arrivalCumulative_succ {k : ℕ} (x : Fin (k+1) → ℝ) (i : Fin k) :
    arrivalCumulative x i.succ = arrivalCumulative x i.castSucc + x i.succ := by
  unfold arrivalCumulative
  have he (j : Fin (k+1)) :
      (if j ≤ i.succ then x j else 0) =
      (if j ≤ i.castSucc then x j else 0)+(if j = i.succ then x j else 0) := by
    by_cases hj : j=i.succ
    · subst j
      simp [Fin.le_def]
    · have E : j ≤ i.succ ↔ j ≤ i.castSucc := by
        have h : j.val ≠ i.val+1 := fun he => hj (Fin.ext he)
        change j.val ≤ i.val+1 ↔ j.val ≤ i.val
        omega
      simp [E,hj]
  simp_rw [he,Finset.sum_add_distrib]
  congr 1
  simp

theorem arrivalCumulative_positive_iff {k : ℕ} (x : Fin (k+1) → ℝ) :
    (∀ i,0<x i) ↔ 0 < arrivalCumulative x 0 ∧ StrictMono (arrivalCumulative x) := by
  rw [arrivalCumulative_zero]
  constructor
  · intro h
    refine ⟨h _, ?_⟩
    intro i j hij
    unfold arrivalCumulative
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hki : k ≤ i
      · simp [hki, hki.trans hij.le]
      · by_cases hkj : k ≤ j <;> simp [hki,hkj,(h k).le]
    · exact ⟨j, Finset.mem_univ _, by simp [not_le_of_gt hij,h j]⟩
  · rintro ⟨hz,hs⟩ i
    refine Fin.cases hz (fun j => ?_) i
    have H := hs (show j.castSucc < j.succ by simp [Fin.lt_def])
    rw [arrivalCumulative_succ] at H
    linarith

def arrivalGapHorizon (k : ℕ) (T : ℝ) : Set (Fin (k+1) → ℝ) :=
  {x | (∀ i,0<x i) ∧ arrivalCumulative x (Fin.last k) ≤ T}

def arrivalTimeSimplex (k : ℕ) (T : ℝ) : Set (Fin (k+1) → ℝ) :=
  {s | 0<s 0 ∧ StrictMono s ∧ s (Fin.last k) ≤ T}

theorem arrivalGapHorizon_measurable (k : ℕ) (T : ℝ) :
    MeasurableSet (arrivalGapHorizon k T) := by
  have he : arrivalGapHorizon k T = (⋂ i : Fin (k+1), {x | 0<x i}) ∩
      {x | arrivalCumulative x (Fin.last k) ≤ T} := by ext x; simp [arrivalGapHorizon]
  rw [he]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (measurableSet_le
      ((measurable_pi_apply _).comp (arrivalCumulative_lebesgue_preserving _).measurable)
      measurable_const)

theorem arrivalCumulative_image_simplex (k : ℕ) (T : ℝ) :
    arrivalCumulative '' (arrivalGapHorizon k T) = arrivalTimeSimplex k T := by
  ext s
  constructor
  · rintro ⟨x,⟨hx,hT⟩,rfl⟩
    have H := (arrivalCumulative_positive_iff x).mp hx
    exact ⟨H.1,H.2,hT⟩
  · intro h
    obtain ⟨x,rfl⟩ := (arrivalCumulative_bijective (k+1)).surjective s
    exact ⟨x,⟨(arrivalCumulative_positive_iff x).mpr ⟨h.1,h.2.1⟩,h.2.2⟩,rfl⟩

theorem arrivalCumulative_measurableEquiv (k : ℕ) :
    ∃ E : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ), ⇑E = arrivalCumulative := by
  let A := Matrix.toLin' (arrivalCumulativeMatrix k)
  let E : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofBijective A (by rw [arrivalCumulative_matrix]; exact arrivalCumulative_bijective k)
  let C : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
    { E with continuous_toFun := E.toLinearMap.continuous_of_finiteDimensional
             continuous_invFun := E.symm.toLinearMap.continuous_of_finiteDimensional }
  exact ⟨C.toHomeomorph.toMeasurableEquiv, arrivalCumulative_matrix k⟩

theorem arrivalCumulative_map_restricted (k : ℕ) (T : ℝ) :
    ((volume : Measure (Fin (k+1)→ℝ)).restrict (arrivalGapHorizon k T)).map
      arrivalCumulative = volume.restrict (arrivalTimeSimplex k T) := by
  obtain ⟨E,hE⟩ := arrivalCumulative_measurableEquiv (k+1)
  have hInv : E ⁻¹' (arrivalTimeSimplex k T) = arrivalGapHorizon k T := by
    rw [← arrivalCumulative_image_simplex, ← hE,Set.preimage_image_eq _ E.injective]
  rw [← hE, ← hInv, ← E.restrict_map,
    show (volume : Measure (Fin (k+1)→ℝ)).map E = volume from
      hE ▸ (arrivalCumulative_lebesgue_preserving (k+1)).map_eq]

def arrivalCensoredDensity {k : ℕ} (r T : ℝ) (x : Fin (k+1) → ℝ) : ℝ≥0∞ :=
  (∏ i, exponentialPDF r (x i)) *
    expMeasure r (Ioi (T-arrivalCumulative x (Fin.last k)))

theorem arrival_ordered_simplex_exact_density (k : ℕ) {r T : ℝ} (hr : 0<r) :
    (((volume : Measure (Fin (k+1)→ℝ)).restrict (arrivalGapHorizon k T)).withDensity
      (arrivalCensoredDensity r T)).map arrivalCumulative =
      ENNReal.ofReal (r^(k+1)*Real.exp (-(r*T))) • volume.restrict (arrivalTimeSimplex k T) := by
  have H : arrivalCensoredDensity (k:=k) r T =ᵐ[
      (volume : Measure (Fin (k+1)→ℝ)).restrict (arrivalGapHorizon k T)]
      (fun _ => ENNReal.ofReal (r^(k+1)*Real.exp (-(r*T)))) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin (k+1)→ℝ)))
      (arrivalGapHorizon_measurable k T)] with x hx
    exact arrival_gaps_censored_janossy_density x hx.1 hr hx.2
  rw [withDensity_congr_ae H, withDensity_const, Measure.map_smul,
    arrivalCumulative_map_restricted]

#print axioms arrival_ordered_simplex_exact_density
#print axioms arrivalCumulative_map_restricted
end AABFluid
