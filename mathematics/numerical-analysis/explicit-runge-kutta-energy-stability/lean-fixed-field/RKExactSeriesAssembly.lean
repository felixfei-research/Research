
import RKSharpInterpolation
import Mathlib.Analysis.Calculus.SmoothSeries

namespace RKUniform
open Filter Set
open scoped BigOperators InnerProductSpace ContDiff Topology NNReal
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem glue_exact_step_samples_into_one_field
    (A : Tableau n) (u : H) (h : ℕ → ℝ)
    (Y P : ℕ → Fin n → H) (F : ℕ → ℝ × H → H) (α : ℕ → ℝ≥0)
    (lim : ℝ≥0) (C : Set (ℝ × H)) (hC : IsCompact C)
    (hSum : Summable (fun k => (α k : ℝ))) (hLim : (∑' k, (α k : ℝ)) ≤ (lim : ℝ))
    (hcs : ∀ k, ContDiff ℝ 1 (F k)) (hLip : ∀ k, LipschitzWith (α k) (F k))
    (hSup : ∀ k z, ‖F k z‖ ≤ (α k : ℝ))
    (hSupport : ∀ k z, z ∉ C → F k z = 0)
    (hSem : ∀ k t x, ⟪x,F k (t,x)⟫_ℝ ≤ 0)
    (hInit : ∀ k, F k (0,u)=0)
    (hStage : ∀ k i, Y k i = u + h k • ∑ j, A.a i j • P k j)
    (hLocal : ∀ k i, F k (A.c i*h k,Y k i) = P k i)
    (hNoCross : ∀ j k, j ≠ k → ∀ i, F j (A.c i*h k,Y k i) = 0)
    (hGrowth : ∀ k, ‖u‖ < ‖u+h k • ∑ i, A.b i • P k i‖) :
    ∃ f : ℝ × H → H, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LipschitzWith lim f ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧ f (0,u)=0 ∧
      ∀ k, ‖u‖ < ‖step A 0 (h k) u (fun t x => f (t,x))‖ := by
  let f (z : ℝ × H) : H := ∑' k, F k z
  have hsumF (z : ℝ × H) : Summable (fun k => F k z) :=
    hSum.of_norm_bounded (fun k => hSup k z)
  have hD (k : ℕ) (z : ℝ × H) : ‖fderiv ℝ (F k) z‖ ≤ (α k : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (hLip k)
  have hdiff : ContDiff ℝ 1 f := by
    apply contDiff_tsum (v := fun (_ : ℕ) k => (α k : ℝ)) hcs (fun _ _ => hSum)
    intro d k z hd
    have hdn : d ≤ 1 := by exact_mod_cast hd
    interval_cases d
    · simpa only [norm_iteratedFDeriv_zero] using hSup k z
    · rw [← norm_iteratedFDeriv_fderiv (n:=0),norm_iteratedFDeriv_zero]
      exact hD k z
  refine ⟨f,hdiff,?_,?_,?_,?_,?_⟩
  · apply hC.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hC.isClosed
    intro z hz
    by_contra ht
    have hvz (k : ℕ) := hSupport k z ht
    exact hz (by simp [f,hvz])
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh (k : ℕ) : ‖F k x-F k y‖ ≤ (α k : ℝ)*‖x-y‖ := by
      simpa [dist_eq_norm] using (hLip k).dist_le_mul x y
    have hs : Summable (fun k => (α k : ℝ)*‖x-y‖) := hSum.mul_right _
    have hsn : Summable (fun k => ‖F k x-F k y‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hs
    rw [dist_eq_norm]
    change ‖(∑' k, F k x)-(∑' k,F k y)‖ ≤ _
    rw [← (hsumF x).tsum_sub (hsumF y)]
    calc
      _ ≤ ∑' k, ‖F k x-F k y‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k, (α k : ℝ)*‖x-y‖ := tsum_le_tsum hh hsn hs
      _ ≤ _ := by rw [tsum_mul_right]; simpa only [dist_eq_norm] using mul_le_mul_of_nonneg_right hLim (norm_nonneg (x-y))
  · intro t x
    have he := (innerSL ℝ x).map_tsum (hsumF (t,x))
    change ⟪x,(∑' k, F k (t,x))⟫_ℝ ≤ 0
    rw [show ⟪x,(∑' k, F k (t,x))⟫_ℝ = ∑' k, ⟪x,F k (t,x)⟫_ℝ from he]
    exact tsum_nonpos (fun k => hSem k t x)
  · simp [f,hInit]
  · intro k
    have hE (i : Fin n) : f (0+A.c i*h k,Y k i) = P k i := by
      simp only [zero_add]
      change (∑' j, F j (A.c i*h k,Y k i)) = _
      rw [tsum_eq_single k (fun j hj => hNoCross j k hj i),hLocal]
    unfold step
    simp_rw [slope_of_identified_samples A 0 (h k) u (Y k) (P k) (fun t x => f (t,x)) (hStage k) hE]
    exact hGrowth k

end
end RKUniform
