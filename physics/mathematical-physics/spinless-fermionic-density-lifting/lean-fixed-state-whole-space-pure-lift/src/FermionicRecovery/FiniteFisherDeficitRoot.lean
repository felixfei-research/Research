import FermionicRecovery.LiteralFiberRoot
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact finite vector Fisher root, with no singular division by density
The actual residual is a sum of one scalar slack square and finitely many
literal squared amplitudes integrated on configuration fibers. Its root is
the ordinary finite vector norm of the scalar slack and the fiber norms.
The actual coordinate difference of that root can be charged to the physical
amplitude differences before any weak differentiation is asserted.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators
namespace FermionicRecovery
open FermionicReservoir
set_option maxHeartbeats 950000

section FiniteVector
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {m : ℕ}

noncomputable def actualDeficitVector (ν : Measure Y) (s : X → ℝ)
    (f : Fin m → X × Y → ℝ) (x : X) : EuclideanSpace ℝ (Fin (m+1)) :=
  (EuclideanSpace.measurableEquiv (Fin (m+1))).symm (Fin.cons (s x) fun j => literalFiberRoot ν (f j) x)

noncomputable def actualDeficitRoot (ν : Measure Y) (s : X → ℝ)
    (f : Fin m → X × Y → ℝ) (x : X) : ℝ :=
  ‖actualDeficitVector ν s f x‖

theorem actualDeficitRoot_sq (ν : Measure Y) (s : X → ℝ) (f : Fin m → X × Y → ℝ) (x : X) :
    actualDeficitRoot ν s f x ^2 = s x^2 + ∑ j, ∫ y, f j (x,y)^2 ∂ν := by
  change ‖actualDeficitVector ν s f x‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  change ‖s x‖^2 + (∑ j : Fin m, ‖literalFiberRoot ν (f j) x‖^2) = _
  simp only [Real.norm_eq_abs,sq_abs,literalFiberRoot_sq]

theorem actualDeficitRoot_measurable (ν : Measure Y) [SigmaFinite ν]
    (s : X → ℝ) (f : Fin m → X × Y → ℝ) (hs : Measurable s) (hf : ∀ j, Measurable (f j)) :
    Measurable (actualDeficitRoot ν s f) := by
  have hV : Measurable (actualDeficitVector ν s f) := by
    apply (EuclideanSpace.measurableEquiv (Fin (m+1))).symm.measurable.comp
    refine measurable_pi_lambda _ (fun j => ?_)
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using hs
    · simpa only [Fin.cons_succ] using literalFiberRoot_measurable ν (f i) (hf i)
  exact hV.norm

theorem actualDeficitRoot_sq_integrable (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    (s : X → ℝ) (f : Fin m → X × Y → ℝ)
    (hs : Integrable (fun x => s x^2) μ)
    (hf : ∀ j, Integrable (fun z => f j z^2) (μ.prod ν)) :
    Integrable (fun x => actualDeficitRoot ν s f x ^2) μ := by
  simp_rw [actualDeficitRoot_sq]
  exact hs.add (integrable_finset_sum _ (fun i _ => (hf i).integral_prod_left))

theorem actualDeficitRoot_diff_sq (ν : Measure Y) (s : X → ℝ)
    (f : Fin m → X × Y → ℝ) (x y : X) :
    (actualDeficitRoot ν s f x-actualDeficitRoot ν s f y)^2 ≤
      (s x-s y)^2 + ∑ j, (literalFiberRoot ν (f j) x-literalFiberRoot ν (f j) y)^2 := by
  let u := actualDeficitVector ν s f x
  let v := actualDeficitVector ν s f y
  have hN := abs_norm_sub_norm_le u v
  have hB : (‖u‖-‖v‖)^2 ≤ ‖u-v‖^2 := by
    simpa only [sq_abs] using
      ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hN)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ] at hB
  change (‖u‖-‖v‖)^2 ≤ ‖s x-s y‖^2 +
    (∑ j : Fin m, ‖literalFiberRoot ν (f j) x-literalFiberRoot ν (f j) y‖^2) at hB
  simpa only [u,v,actualDeficitRoot,Real.norm_eq_abs,sq_abs] using hB

theorem actualDeficitRoot_shift_energy (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (s : X → ℝ) (f : Fin m → X × Y → ℝ)
    (hs : Measurable s) (hs₂ : Integrable (fun x => s x^2) μ)
    (hf : ∀ j, Measurable (f j)) (hf₂ : ∀ j, Integrable (fun z => f j z^2) (μ.prod ν))
    (S : X → X) (hS : MeasurePreserving S μ μ) :
    (∫ x, (actualDeficitRoot ν s f (S x)-actualDeficitRoot ν s f x)^2 ∂μ) ≤
      (∫ x, (s (S x)-s x)^2 ∂μ) +
        ∑ j, ∫ z, (f j (S z.1,z.2)-f j z)^2 ∂(μ.prod ν) := by
  have hDiff {u : X → ℝ} (hu : Measurable u) (hu₂ : Integrable (fun x => u x^2) μ) :
      Integrable (fun x => (u (S x)-u x)^2) μ := by
    have hU := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hu₂
    have hSU : MemLp (u ∘ S) 2 μ := hU.comp_measurePreserving hS
    exact (memLp_two_iff_integrable_sq (hSU.sub hU).aestronglyMeasurable).mp (hSU.sub hU)
  have hD := hDiff (actualDeficitRoot_measurable ν s f hs hf) (actualDeficitRoot_sq_integrable μ ν s f hs₂ hf₂)
  have hSD := hDiff hs hs₂
  have hFD (j : Fin m) := hDiff (literalFiberRoot_measurable ν (f j) (hf j))
    (literalFiberRoot_sq_integrable μ ν (f j) (hf₂ j))
  calc
    _ ≤ ∫ x, (s (S x)-s x)^2 +
        ∑ j, (literalFiberRoot ν (f j) (S x)-literalFiberRoot ν (f j) x)^2 ∂μ :=
      integral_mono hD (hSD.add (integrable_finset_sum _ (fun j _ => hFD j)))
        (fun x => actualDeficitRoot_diff_sq ν s f (S x) x)
    _ = (∫ x, (s (S x)-s x)^2 ∂μ)+(∑ j, ∫ x,
        (literalFiberRoot ν (f j) (S x)-literalFiberRoot ν (f j) x)^2 ∂μ) := by
      rw [integral_add hSD (integrable_finset_sum _ (fun j _ => hFD j)),
        integral_finset_sum _ (fun j _ => hFD j)]
    _ ≤ _ := add_le_add_left
      (Finset.sum_le_sum (fun j _ => literalFiberRoot_actual_shift_sq_bound μ ν (f j) (hf j) (hf₂ j) S hS)) _

end FiniteVector

section ActualKinetic
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
variable (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ] (ν : Measure Y) [SigmaFinite ν]
variable {m : ℕ}

theorem actualDeficitRoot_weak_kinetic_from_physical_component_shifts
    (s : X → ℝ) (f : Fin m → X × Y → ℝ)
    (hs : Measurable s) (hs₂ : Integrable (fun x => s x^2) μ)
    (hf : ∀ j, Measurable (f j)) (hf₂ : ∀ j, Integrable (fun z => f j z^2) (μ.prod ν))
    (v : X) (K₀ : ℝ) (K : Fin m → ℝ) (hK₀ : 0 ≤ K₀) (hK : ∀ j, 0 ≤ K j)
    (hTr : ∀ w : X, MeasurePreserving (fun x : X => x+w) μ μ)
    (hBase : ∀ h : ℝ, 0 < h → (∫ x, (s (x+h • v)-s x)^2 ∂μ) ≤ h^2*K₀)
    (hComp : ∀ j (h : ℝ), 0 < h →
      (∫ z, (f j (z.1+h • v,z.2)-f j z)^2 ∂(μ.prod ν)) ≤ h^2*K j) :
    ∃ q : X → ℝ, Measurable q ∧ Integrable (fun x => q x^2) μ ∧
      IsWeakDirectionalDerivative (μ := μ) v (actualDeficitRoot ν s f) q ∧
      (∫ x, q x^2 ∂μ) ≤ K₀+∑ j, K j := by
  let root := actualDeficitRoot ν s f
  let E := K₀+∑ j, K j
  have hE : 0 ≤ E := add_nonneg hK₀ (Finset.sum_nonneg (fun j _ => hK j))
  have hM := actualDeficitRoot_measurable ν s f hs hf
  have hI := actualDeficitRoot_sq_integrable μ ν s f hs₂ hf₂
  have hL := (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr hI
  have hD (h : ℝ) (hh : 0 < h) : (∫ x, (root (x+h • v)-root x)^2 ∂μ) ≤ h^2*E := by
    calc
      _ ≤ _ := actualDeficitRoot_shift_energy μ ν s f hs hs₂ hf hf₂ _ (hTr (h • v))
      _ ≤ h^2*K₀+∑ j, h^2*K j := add_le_add (hBase h hh) (Finset.sum_le_sum (fun j _ => hComp j h hh))
      _ = _ := by unfold E; rw [← Finset.mul_sum,mul_add]
  have hPair := compact_test_pairing_of_actual_positive_differences root hM hI v E hE hTr hD
  obtain ⟨q,hqM,hqI,hqW,hqE⟩ :=
    weakDirectionalDerivative_of_bounded_test_pairing v root hL (Real.sqrt E) (Real.sqrt_nonneg E) hPair
  exact ⟨q,hqM,hqI,hqW,by simpa only [Real.sq_sqrt hE] using hqE⟩

end ActualKinetic
end FermionicRecovery
