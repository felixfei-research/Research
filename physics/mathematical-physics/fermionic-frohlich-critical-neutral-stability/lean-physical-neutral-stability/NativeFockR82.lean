import NativeFockR81
import NeutralFrohlichActualNearestShortWeakCommutator

/-! Physical finite-Fock weak short-field derivative against its own
scalar field-density test, at fixed state. C¹ compact support of that
test is explicit. Electron-dependent test product-rule and long-shift
derivative still remain to assemble the integrated commutator. -/
noncomputable section
open MeasureTheory Set Filter
open Topology
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem physical_short_field_deriv_fixed_state (K : ℕ) (x : ι → PhysSpace)
    (hx : Function.Injective x) (c0 α : ℝ) (hc0 : 0<c0) (hα : 0<α)
    (hTie : ∀ i j k:ι,i≠j→i≠k→j≠k→dist (x i) (x k)≠dist (x i) (x j))
    (hCap : ∀ i j:ι,i≠j→dist (x i) (x j)≠4*globalRadius c0 α)
    (ψ : ∀ n, Sector n → E) (hψ : ∀ n ≤ K, MemLp (ψ n) 2 (ν n))
    (hB : ∀ n ≤ K, Bosonic (ψ n)) (hdens : ContDiff ℝ 1 (finiteFieldDensity K ψ))
    (hcompact : HasCompactSupport (finiteFieldDensity K ψ)) (i : ι) (l : Fin 3) :
    let R := localRadius c0 α (nearestSeparation x i)
    let r := actualRadiusPath x i i (physBasis l) c0 α
    let g := actualParticleRadiusDerivative x c0 α i i l
    HasDerivAt (fun t => fieldExpectationActual K
      (scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (particleCoordinateMove x i (physBasis l) t i)) ψ)
      ((∫ y, scaledShortProfile R R⁻¹ (fixedRadialH l) (x i) y *
          fderiv ℝ (finiteFieldDensity K ψ) y (physBasis l)) +
        g*(∫ y, scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) (x i) y * finiteFieldDensity K ψ y)) 0 := by
  dsimp only
  let r := actualRadiusPath x i i (physBasis l) c0 α
  let R := localRadius c0 α (nearestSeparation x i)
  let f : ℝ → PhysSpace → ℝ := fun t =>
    scaledShortProfile (r t) (r t)⁻¹ (fixedRadialH l) (particleCoordinateMove x i (physBasis l) t i)
  let φ := finiteFieldDensity K ψ
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  have hHm : Measurable (fixedRadialH l) := unit_radial_H_measurable _ hχ l
  have hHI : Integrable (fun y=>‖fixedRadialH l y‖^2) volume :=
    unit_radial_H_sq_integrable _ hχ hright hχb l
  obtain ⟨ε,hε,hnear⟩ := actual_radius_path_differentiable_near_regular x hx c0 α hTie hCap i i (physBasis l)
  have hr0 : r 0 = R := by unfold r actualRadiusPath R; rw [particle_coordinate_move_zero]
  have hR : 0 < R := actual_short_frame_radius_pos x hx c0 α hc0 hα i
  have hcont : ContinuousAt r 0 := (hnear 0 (Metric.mem_ball_self hε)).1.continuousAt
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r t :=
    continuousAt_const.eventually_lt hcont (by rwa [hr0])
  have hEq : (fun t => fieldExpectationActual K (f t) ψ) =ᶠ[𝓝 (0:ℝ)]
      (fun t => ∫ y, f t y * φ y) := by
    filter_upwards [hpos] with t ht
    have hm : Measurable (f t) := by
      unfold f scaledShortProfile
      exact (hHm.comp (by fun_prop)).const_mul _
    have hf : MemLp (f t) 2 volume := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
      (actual_scaled_profile_sq_integrable _ _ ht _ hHI _)
    exact physical_finiteField_density K (f t) ψ hf hψ hB
  have H := actual_particle_short_self_weak_pairing_regular x hx c0 α hc0 hα hTie hCap i l φ hdens hcompact
  exact H.congr_of_eventuallyEq hEq

end NeutralFrohlichFock
