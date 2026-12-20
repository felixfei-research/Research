import FermionicCompactness.ActualDensityTightness
import FermionicCompactness.ConcreteConfigurationBoxes
import Mathlib.Order.Filter.Finite

/-!
# The input strong root limit forbids configuration mass escape

No compactness, uniform decay, or moment premise is imposed on the sequence.
The estimate uses exact density of the same wavefunctions and the union bound
over the actual physical particle coordinates. The configuration density is
only required symmetric almost everywhere, as for Sobolev antisymmetry.
-/
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace FermionicCompactness
set_option maxHeartbeats 800000

variable {d n : ℕ}

private theorem oneBodyCube_tail_tendsto
    (a : PhysicalPoint d → ℝ) (ha : Integrable (fun x => a x^2) volume) :
    Tendsto (fun R : ℕ => ∫ x in (oneBodyCube d (-(R:ℝ)) R)ᶜ, a x^2)
      atTop (𝓝 0) := by
  let S (R : ℕ) := (oneBodyCube d (-(R:ℝ)) R)ᶜ
  have hS (R : ℕ) : MeasurableSet (S R) := (oneBodyCube_measurableSet d (-(R:ℝ)) R).compl
  have hAnti : Antitone S := by
    intro R R' h
    have h' : (R : ℝ) ≤ (R' : ℝ) := by exact_mod_cast h
    apply compl_subset_compl.mpr
    intro x hx
    apply mem_univ_pi.mpr
    intro i
    have hi := mem_univ_pi.mp hx i
    exact ⟨(neg_le_neg h').trans hi.1, hi.2.trans_le h'⟩
  have hEmpty : (⋂ R, S R) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hBdd (i : Fin (d+1)) : ∃ R : ℕ, |x i| < (R:ℝ) := exists_nat_gt _
    choose f hf using hBdd
    let R := ∑ i, f i
    have hAbs (i : Fin (d+1)) : |x i| < (R:ℝ) := by
      apply (hf i).trans_le
      have hSum : f i ≤ R := by
        unfold R
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
      exact (Nat.cast_le (α := ℝ)).mpr hSum
    have hIn : x ∈ oneBodyCube d (-(R:ℝ)) R := by
      apply mem_univ_pi.mpr
      intro i
      exact ⟨(abs_lt.mp (hAbs i)).1.le,(abs_lt.mp (hAbs i)).2⟩
    exact (mem_iInter.mp hx R) hIn
  simpa only [hEmpty, Measure.restrict_empty, integral_zero_measure] using
    (tendsto_setIntegral_of_antitone hS hAnti ⟨0,ha.integrableOn⟩)

theorem all_root_density_tails_uniform_from_L2
    (a : ℕ → PhysicalPoint d → ℝ) (a₀ : PhysicalPoint d → ℝ)
    (hMeas : ∀ k, Measurable (a k)) (hMeas₀ : Measurable a₀)
    (hI : ∀ k, Integrable (fun x => (a k x)^2) volume)
    (hI₀ : Integrable (fun x => a₀ x^2) volume)
    (hConv : Tendsto (fun k => ∫ x, (a k x-a₀ x)^2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∫ x in (oneBodyCube d (-R) R)ᶜ, a k x^2) ≤ η := by
  have hCut : ∀ᶠ k : ℕ in atTop, (∫ x, (a k x-a₀ x)^2) < η/4 :=
    hConv.eventually (gt_mem_nhds (by positivity : 0 < η/4))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hCut
  have hRef : ∀ᶠ R : ℕ in atTop, (∫ x in (oneBodyCube d (-(R:ℝ)) R)ᶜ, a₀ x^2) < η/4 :=
    (oneBodyCube_tail_tendsto a₀ hI₀).eventually (gt_mem_nhds (by positivity : 0 < η/4))
  have hFin : ∀ᶠ R : ℕ in atTop, ∀ k ∈ Finset.range M,
      (∫ x in (oneBodyCube d (-(R:ℝ)) R)ᶜ, a k x^2) < η :=
    (eventually_all_finset (Finset.range M)).2 (fun k _ =>
      (oneBodyCube_tail_tendsto (a k) (hI k)).eventually (gt_mem_nhds hη))
  obtain ⟨R,hPos,hR,hRFin⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hRef.and hFin)).exists
  refine ⟨(R:ℝ),by exact_mod_cast hPos,?_⟩
  intro k
  by_cases hk : k < M
  · exact (hRFin k (Finset.mem_range.mpr hk)).le
  · let S := (oneBodyCube d (-(R:ℝ)) R)ᶜ
    have hLp := (memLp_two_iff_integrable_sq (hMeas k).aestronglyMeasurable).mpr (hI k)
    have hLp₀ := (memLp_two_iff_integrable_sq hMeas₀.aestronglyMeasurable).mpr hI₀
    have hDiff : Integrable (fun x => (a k x-a₀ x)^2) volume :=
      (memLp_two_iff_integrable_sq (hLp.sub hLp₀).aestronglyMeasurable).mp (hLp.sub hLp₀)
    calc
      _ ≤ ∫ x in S, 2*((a k x-a₀ x)^2+(a₀ x)^2) := by
        apply integral_mono (hI k).integrableOn
          ((hDiff.integrableOn.add hI₀.integrableOn).const_mul 2)
        intro x
        change (a k x)^2 ≤ 2*((a k x-a₀ x)^2+a₀ x^2)
        nlinarith only [sq_nonneg (a k x-2*a₀ x)]
      _ = 2*((∫ x in S, (a k x-a₀ x)^2)+(∫ x in S, a₀ x^2)) := by
        rw [integral_const_mul, integral_add hDiff.integrableOn hI₀.integrableOn]
      _ ≤ η := by
        have hDD := setIntegral_le_integral (s := S) hDiff (Eventually.of_forall fun _ => sq_nonneg _)
        linarith [hDD, hM k (Nat.le_of_not_gt hk), hR]

theorem configuration_cube_tail_from_own_one_body_density
    (U : PhysicalConfig d n → ℝ) (hI : Integrable U volume)
    (hU : ∀ X, 0 ≤ U X)
    (hPerm : ∀ σ : Equiv.Perm (Fin (n+1)),
      (fun X : PhysicalConfig d n => U (X ∘ σ)) =ᵐ[volume] U)
    (a : PhysicalPoint d → ℝ)
    (hρ : physicalOneBodyIntensity (volume : Measure (PhysicalPoint d)) U =ᵐ[volume]
      (fun x => a x^2)) (R : ℝ) :
    (∫ X in (configurationCube d n (-R) R)ᶜ, U X) ≤
      ∫ x in (oneBodyCube d (-R) R)ᶜ, a x^2 := by
  let A := (oneBodyCube d (-R) R)ᶜ
  have hE : (configurationCube d n (-R) R)ᶜ = anyParticleEvent (X := PhysicalPoint d) n A := by
    ext X
    simp only [mem_compl_iff, configurationCube_mem, anyParticleEvent, mem_iUnion, coordinateEvent,
      A, mem_preimage]
    exact not_forall
  rw [hE]
  refine (configuration_union_tail_le_signed_state_marginal volume U hI hU hPerm A
    (oneBodyCube_measurableSet d (-R) R).compl).trans_eq ?_
  exact integral_congr_ae (ae_restrict_of_ae hρ)

end FermionicCompactness
