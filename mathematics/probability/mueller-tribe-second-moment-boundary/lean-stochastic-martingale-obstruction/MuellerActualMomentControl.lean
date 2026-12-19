import MuellerWeakPairAdapter
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ENNReal
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : ℕ}

theorem tensor_support_rectangle {f g : Euc d → ℝ} {A B : Set (Euc d)}
    (hf : Function.support f ⊆ A) (hg : Function.support g ⊆ B) :
    Function.support (tensorTest f g) ⊆ A ×ˢ B := by
  intro z hz
  exact ⟨hf (fun a => hz (by simp [tensorTest,a])), hg (fun a => hz (by simp [tensorTest,a]))⟩

theorem physical_singular_measurable (p κ : ℝ) : Measurable (physicalSingular (d:=d) p κ) := by
  rw [show physicalSingular (d:=d) p κ = actualPairSingular p κ ∘ physicalToNormal d by
    funext z; exact (physical_singular_coordinate_readout p κ z).symm]
  exact (actualPairSingular_measurable p κ).comp (physicalToNormal d).measurable

theorem stochastic_tensor_integrability_from_cutoff
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → Ω → Measure (Euc d)) [∀ s w, IsLocallyFiniteMeasure (u s w)]
    (hu : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1)) (p κ : ℝ)
    (D : ActualCutoffTests μ T u p κ)
    (f g : Euc d → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Integrable (fun z : Ω × ℝ => ∫ x,tensorTest f g x
      ∂((u z.2 z.1).prod (u z.2 z.1)).withDensity (physicalSingular p κ)) (μ.prod (timeMeasure t)) ∧
    Integrable (tensorTest f g) (physicalPairLaw μ (u t)) ∧
    (∀ᵐ s ∂timeMeasure t,
       Integrable (tensorTest (laplacian f) g) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f (laplacian g)) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f g) ((physicalPairLaw μ (u s)).withDensity (physicalSingular p κ))) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Euc d)).1
    (hfc.union hgc).isBounded
  let L : Set (Euc d) := closedBall 0 R
  let K := L ×ˢ L
  have hL : MeasurableSet L := measurableSet_closedBall
  have hK : MeasurableSet K := hL.prod hL
  have hKc : IsCompact K := (isCompact_closedBall (0:Euc d) R).prod (isCompact_closedBall (0:Euc d) R)
  have hSf : tsupport f ⊆ L := (subset_union_left : tsupport f ⊆ tsupport f ∪ tsupport g).trans hR
  have hSg : tsupport g ⊆ L := (subset_union_right : tsupport g ⊆ tsupport f ∪ tsupport g).trans hR
  have hSF := tensor_support_rectangle ((subset_tsupport f).trans hSf) ((subset_tsupport g).trans hSg)
  have hDF := tensor_support_rectangle ((laplacian_support_subset_tsupport f).trans hSf)
    ((subset_tsupport g).trans hSg)
  have hDG := tensor_support_rectangle ((subset_tsupport f).trans hSf)
    ((laplacian_support_subset_tsupport g).trans hSg)
  have hcF : Continuous (tensorTest f g) :=
    (hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)
  have hcDF : Continuous (tensorTest (laplacian f) g) :=
    ((continuous_laplacian_C2 hf).comp continuous_fst).mul (hg.continuous.comp continuous_snd)
  have hcDG : Continuous (tensorTest f (laplacian g)) :=
    (hf.continuous.comp continuous_fst).mul ((continuous_laplacian_C2 hg).comp continuous_snd)
  obtain ⟨A,hA⟩ := continuous_support_norm_bound hcF hKc hSF
  obtain ⟨B,hB⟩ := continuous_support_norm_bound hcDF hKc hDF
  obtain ⟨C,hC⟩ := continuous_support_norm_bound hcDG hKc hDG
  obtain ⟨θ,hθ,hθc,hθp,hθ1⟩ := compact_ball_cutoff (d:=d) R
  let a := D.chooseTest θ hθ hθc hθp
  have hCut : ∀ s ∈ Icc 0 T, ∀ᵐ w ∂μ, u s w L ≤ ENNReal.ofReal (a.obs w s) := by
    intro s _
    apply Eventually.of_forall
    intro w
    rw [D.obs θ hθ hθc hθp]
    exact one_particle_cutoff_bound (u s w) L hL θ hθ.continuous hθc hθp
      (fun x hx => by rw [hθ1 x hx])
  let q : Euc d × Euc d → ℝ≥0∞ := fun z => ENNReal.ofReal (θ z.1)*ENNReal.ofReal (θ z.2)
  have hq : Measurable q := ((hθ.continuous.measurable.comp measurable_fst).ennreal_ofReal).mul
    ((hθ.continuous.measurable.comp measurable_snd).ennreal_ofReal)
  have hq1 : ∀ z ∈ K, q z = 1 := by
    intro z hz
    dsimp [q]
    rw [hθ1 _ hz.1,hθ1 _ hz.2]
    simp
  have hqB : ∀ z, ‖tensorTest f g z‖ₑ ≤ ENNReal.ofReal A * q z := by
    intro z
    by_cases hz : z∈K
    · rw [hq1 z hz,mul_one, ← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hA z)
    · have h0 : tensorTest f g z = 0 := Function.notMem_support.1 (fun hz' => hz (hSF hz'))
      simp [h0]
  have hV := physical_singular_measurable (d:=d) p κ
  have hB' := a.bracketIntegrable T ⟨hT,le_rfl⟩
  have hS := D.selfBracket θ hθ hθc hθp
  have hQ := compact_mixed_bracket_integrable μ T u hu _ q hV hq (fun w => a.bracket w T) hB' hS
    (tensorTest f g) hcF.measurable (ENNReal.ofReal A) ENNReal.ofReal_ne_top hqB
  have hSub : μ.prod (timeMeasure t) ≤ μ.prod (timeMeasure T) := by
    unfold timeMeasure
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl (Ioc_subset_Ioc_right ht.2)) le_rfl
  have hP := actual_pair_measure_jointly_measurable μ u hu
  have hPS := actual_pair_source_measure_measurable μ u hu _ hV
  have hTimeK := (time_mix_mass_mono _ hP hK ht.2).trans_lt
    (actual_pair_time_rectangle_finite μ T hT u hu L hL a hCut)
  have hTimeS := (time_mix_mass_mono _ hPS hK ht.2).trans_lt
    (actual_pair_time_source_finite μ T u hu _ q hV hq (fun w => a.bracket w T) hB' hS K hK
      (fun z hz => le_of_eq (hq1 z hz).symm))
  have hu' s : Measurable fun w => (u s w).prod (u s w) :=
    hu.comp (measurable_id.prodMk measurable_const)
  have htK := pair_rectangle_finite_from_cutoff_square μ (u t) (hu' t) L hL _ (a.obs_sq_fixed hT ht) (hCut t ht)
  have htF : Integrable (tensorTest f g) (physicalPairLaw μ (u t)) :=
    (integrableOn_iff_integrable_of_support_subset hSF).1
      (Measure.integrableOn_of_bounded htK.ne hcF.measurable.aestronglyMeasurable (Eventually.of_forall hA))
  refine ⟨hQ.mono_measure hSub,htF,?_⟩
  filter_upwards [
    (compact_kernel_support_integrals (timeMeasure t) _ hP K hK hTimeK _ hcDF.measurable hDF B hB).2.1,
    (compact_kernel_support_integrals (timeMeasure t) _ hP K hK hTimeK _ hcDG.measurable hDG C hC).2.1,
    (compact_kernel_support_integrals (timeMeasure t) _ hPS K hK hTimeS _ hcF.measurable hSF A hA).2.1]
      with s h1 h2 h3
  exact ⟨h1,h2,h3⟩

#print axioms stochastic_tensor_integrability_from_cutoff
end
end MuellerMartingale
