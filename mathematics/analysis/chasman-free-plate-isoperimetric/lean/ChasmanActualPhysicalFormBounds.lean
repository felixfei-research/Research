import ChasmanActualFormBounds
import ChasmanActualLebesgueMain

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 2200000
namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- Actual coordinate trial field and both literal jets are bounded on
any measure supported in a finite positive-radius interval. -/
theorem actual_bounded_coordinate_jets (μ:Measure (Fin d→ℝ)) (y:Fin d→ℝ)
    {R:ℝ} (hR:1≤R)
    (hsupp:∀ᵐ x ∂μ,0<actualRadius (x-y) ∧ actualRadius (x-y)≤R):
    (∀ i,PlateBounded μ (fun x => actualRadialTrial M.extρ (x-y) i)) ∧
    (∀ i j,PlateBounded μ (fun x => actualTrialGradient M.extρ M.extA (x-y) i j)) ∧
    (∀ i j k,PlateBounded μ (fun x => actualTrialHessian M.extρ M.extA M.extP (x-y) i j k)) := by
  let r : (Fin d→ℝ)→ℝ := fun x=>actualRadius (x-y)
  have hr : Continuous r:=actual_radius_continuous.comp (continuous_id.sub continuous_const)
  have hrB : PlateBounded μ r := by
    refine ⟨hr.measurable.aestronglyMeasurable,R,by linarith,?_⟩
    filter_upwards [hsupp] with x hx
    change ‖actualRadius (x-y)‖≤R
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1.le]; exact hx.2
  obtain ⟨hρ,hA,hq,hP⟩:=M.actual_bounded_radial_profiles μ y hR hsupp
  have hB : PlateBounded μ (fun x=> M.extρ (r x)/r x) := by
    apply (hA.add (hrB.mul hq)).congr
    filter_upwards [hsupp] with x hx
    change M.extA (r x)+r x*M.extQ (r x)=M.extρ (r x)/r x
    have hn:r x≠0:=hx.1.ne'
    unfold extQ radialQ radialB
    field_simp [hn]
    <;> ring
  have he (i:Fin d):PlateBounded μ (fun x=>actualUnit (x-y) i) := by
    refine ⟨?_,1,zero_le_one,?_⟩
    · unfold actualUnit
      exact (((continuous_apply i).comp (continuous_id.sub continuous_const)).measurable.div hr.measurable).aestronglyMeasurable
    · filter_upwards [hsupp] with x hx
      have H:=actual_unit_radius_norm (x-y) hx.1
      have H1:(actualUnit (x-y) i)^2≤1:=H ▸
        Finset.single_le_sum (fun k _ => sq_nonneg (actualUnit (x-y) k)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    exact hρ.mul (he i)
  · intro i j
    exact (hB.mul (PlateBounded.const (actualDelta i j))).add
      (((hA.sub hB).mul (he i)).mul (he j))
  · intro i j k
    exact ((((hP.add ((PlateBounded.const 3).mul hq)).mul (he i)).mul (he j)).mul (he k)).sub
      (hq.mul ((((PlateBounded.const (actualDelta i j)).mul (he k)).add
      ((PlateBounded.const (actualDelta i k)).mul (he j))).add
      ((PlateBounded.const (actualDelta j k)).mul (he i))))

/-- All H² L²-component conditions and actual physical quadratic-form
integrability, not hypotheses on supplied trial energies. -/
theorem actual_bounded_weak_components (μ:Measure (Fin d→ℝ)) [IsFiniteMeasure μ]
    (y:Fin d→ℝ) {R:ℝ} (hR:1≤R)
    (hsupp:∀ᵐ x ∂μ,0<actualRadius (x-y) ∧ actualRadius (x-y)≤R)
    (σ τ:ℝ) (i:Fin d):
    Integrable (fun x => (actualRadialTrial M.extρ (x-y) i)^2) μ ∧
    (∀ j, Integrable (fun x => (actualTrialGradient M.extρ M.extA (x-y) i j)^2) μ) ∧
    (∀ j k, Integrable (fun x => (actualTrialHessian M.extρ M.extA M.extP (x-y) i j k)^2) μ) ∧
    Integrable (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) μ ∧
    Integrable (fun x=>actualPlateTrialMass M.extρ (x-y) i) μ := by
  obtain ⟨hf,hg,hh⟩:=M.actual_bounded_coordinate_jets μ y hR hsupp
  refine ⟨(hf i).sq.integrable,fun j=>(hg i j).sq.integrable,
    fun j k=>(hh i j k).sq.integrable,?_,(hf i).sq.integrable⟩
  unfold actualPlateTrialEnergy
  have hH : PlateBounded μ
      (fun x=> ∑ j:Fin d,∑ k:Fin d,(actualTrialHessian M.extρ M.extA M.extP (x-y) i j k)^2) :=
    PlateBounded.sum Finset.univ _ (fun j _=>PlateBounded.sum Finset.univ _ (fun k _=>(hh i j k).sq))
  have hL : PlateBounded μ
      (fun x=> (∑ j:Fin d,actualTrialHessian M.extρ M.extA M.extP (x-y) i j j)^2) :=
    (PlateBounded.sum Finset.univ _ (fun j _=>hh i j j)).sq
  have hG : PlateBounded μ
      (fun x=> ∑ j:Fin d,(actualTrialGradient M.extρ M.extA (x-y) i j)^2) :=
    PlateBounded.sum Finset.univ _ (fun j _=>(hg i j).sq)
  exact ((((PlateBounded.const (1-σ)).mul hH).add ((PlateBounded.const σ).mul hL)).add
    ((PlateBounded.const τ).mul hG)).integrable

theorem actual_form_integrable_on_bounded_lebesgue (hd:2≤d)
    (Ω:Set (Fin d→ℝ)) (hΩ:MeasurableSet Ω) (hbounded:Bornology.IsBounded Ω)
    (y:Fin d→ℝ) (σ τ:ℝ) (i:Fin d):
    IntegrableOn (fun x=>actualPlateTrialEnergy σ τ M.extρ M.extA M.extP (x-y) i) Ω volume ∧
    IntegrableOn (fun x=>actualPlateTrialMass M.extρ (x-y) i) Ω volume := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  letI : IsFiniteMeasure (volume.restrict Ω):=⟨by
    rw [Measure.restrict_apply_univ]
    exact hbounded.measure_lt_top⟩
  have hcont : Continuous (fun x:Fin d→ℝ=>actualRadius (x-y)):=
    actual_radius_continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨R,hB⟩:=hbounded.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have hsupp:∀ᵐ x ∂volume.restrict Ω,0<actualRadius (x-y) ∧ actualRadius (x-y)≤max 1 R:=by
    filter_upwards [ae_restrict_mem hΩ, actual_pos_radius_ae (volume.restrict Ω) y] with x hx hx'
    have H:=hB x (subset_closure hx)
    rw [Real.norm_eq_abs,abs_of_nonneg hx'.le] at H
    exact ⟨hx',H.trans (le_max_right _ _)⟩
  exact (M.actual_bounded_weak_components (volume.restrict Ω) y (le_max_left 1 R) hsupp σ τ i).2.2.2

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_bounded_coordinate_jets
#print axioms ActualRegularBesselMode.actual_bounded_weak_components
#print axioms ActualRegularBesselMode.actual_form_integrable_on_bounded_lebesgue
end
end ChasmanFreePlate
