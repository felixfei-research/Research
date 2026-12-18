import WassersteinHermiteNecessityDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem CubicTensor.hermiteField_smooth (K : CubicTensor E) (tr : E) {m : WithTop ℕ∞} :
    ContDiff ℝ m (K.hermiteField tr) := by
  change ContDiff ℝ m (fun x => (1/6:ℝ) • (K.leftMap x x-tr))
  exact ((K.leftMap.contDiff.clm_apply contDiff_id).sub contDiff_const).const_smul _

theorem CubicTensor.tensor_cube_of_cubic_cube (K : CubicTensor E)
    {c : ℝ} {l : E →L[ℝ] ℝ} (hl : ∀ x, K.cubic x=c*(l x)^3) :
    ∀ x y z, K.form x y z=c*l x*l y*l z := by
  intro x y z
  have h := K.cubic_polarization x y z
  simp only [hl,map_add] at h
  linear_combination h/6

theorem CubicTensor.rank_one_necessary (p : ℝ) (hp : 2<p) (ρ : E → ℝ≥0)
    (hρ : Continuous ρ) (hρp : ∀ x, 0<ρ x)
    (K : CubicTensor E) (tr : E)
    (hlocal : IsLocallyFiniteMeasure (ν.withDensity fun x=>ρ x))
    (hInt : Integrable (fun x=>‖K.hermiteField tr x‖^p) (ν.withDensity fun x=>ρ x))
    (hmin : ∀ W : E → E, Continuous W → HasCompactSupport W →
      ZeroWeightedDivergence (ν.withDensity fun x=>ρ x) W →
      momentAction p (ν.withDensity fun x=>ρ x) (K.hermiteField tr) ≤
        momentAction p (ν.withDensity fun x=>ρ x) (K.hermiteField tr+W)) :
    ∃ (c : ℝ) (l : E →L[ℝ] ℝ), ∀ x y z, K.form x y z=c*l x*l y*l z := by
  obtain ⟨c,l,hl⟩ := K.cubic_cube_of_homogeneous_eikonal
    (K.eikonal_from_centered_field tr (centered_wedge_from_dual_curl p hp K tr
      (fun x u v => dual_curl_at_nonzero_of_min ν p hp.le ρ hρ hρp _
        (K.hermiteField_smooth tr) hlocal hInt hmin x u v)))
  exact ⟨c,l,K.tensor_cube_of_cubic_cube hl⟩

#print axioms CubicTensor.rank_one_necessary
end WassersteinHermite
