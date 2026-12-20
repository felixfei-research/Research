import FermionicCompactness.GenuineFiniteRankBound
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Pure compactness from the actual box-average estimates

Every projection in this theorem is the actual cell mean of the same input
wavefunction, not a supplied low-rank approximation. Its finitely many
coefficients are bounded using the true global squared norm. Compactness
then follows from finite-dimensional compact coefficient boxes in the
genuine L² topology. The physical density/translation modules supply the
approximation premise using actual equal-volume cells.
-/
open Filter Set MeasureTheory
open scoped ENNReal BigOperators Topology
namespace FermionicCompactness
set_option maxHeartbeats 850000

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem abs_cellMean_le_of_global_sq {A : ℝ} {Q : Set X}
    (hQ : MeasurableSet Q) (hPos : 0 < (μ Q).toReal) (hFin : μ Q ≠ ∞)
    (u : X → ℝ) (hu : Measurable u) (hI : Integrable (fun x => u x^2) μ)
    (hA : (∫ x, u x^2 ∂μ) ≤ A) :
    |cellMean (μ := μ) Q u| ≤ (A + (μ Q).toReal)/(2*(μ Q).toReal) := by
  let ρ := μ.restrict Q
  have hOne : Integrable (fun _ : X => (1 : ℝ)) ρ :=
    integrableOn_const hFin (by finiteness)
  have hS : Integrable (fun x => (u x^2+1)/2) ρ := (hI.integrableOn.add hOne).div_const 2
  have hPt (x : X) : |u x| ≤ (u x^2+1)/2 := by
    nlinarith only [sq_nonneg (|u x|-1), sq_abs (u x)]
  have hAbs : Measurable (fun x => |u x|) := by
    simpa only [Real.norm_eq_abs] using hu.norm
  have hU : Integrable (fun x => |u x|) ρ := by
    refine hS.mono' hAbs.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hPt x
  have hOneInt : (∫ _ : X, (1 : ℝ) ∂ρ) = (μ Q).toReal := by
    rw [integral_const]
    simp [ρ, Measure.real]
  have hUI : (∫ x, |u x| ∂ρ) ≤ (A+(μ Q).toReal)/2 := by
    calc
      _ ≤ ∫ x, (u x^2+1)/2 ∂ρ := integral_mono hU hS hPt
      _ = ((∫ x, u x^2 ∂ρ)+(μ Q).toReal)/2 := by
        rw [integral_div, integral_add hI.integrableOn hOne, hOneInt]
      _ ≤ _ := div_le_div_of_nonneg_right
        (add_le_add_right ((setIntegral_le_integral hI (Eventually.of_forall fun _ => sq_nonneg _)).trans hA) _)
        (by norm_num)
  unfold cellMean
  rw [abs_div, abs_of_pos hPos]
  calc
    _ ≤ ((A+(μ Q).toReal)/2)/(μ Q).toReal := by
      have hAbsInt : |∫ x, u x ∂ρ| ≤ ∫ x, |u x| ∂ρ := by
        simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := ρ) u)
      exact div_le_div_of_nonneg_right (hAbsInt.trans hUI) hPos.le
    _ = _ := by ring

private noncomputable def cellCoefficientLp (m : ℕ) (Q : Fin m → Set X)
    (hQ : ∀ j, MeasurableSet (Q j)) (hF : ∀ j, μ (Q j) ≠ ∞)
    (c : Fin m → ℝ) : Lp ℝ 2 μ :=
  ∑ j, c j • indicatorConstLp 2 (hQ j) (hF j) (1 : ℝ)

private theorem cellCoefficientLp_continuous (m : ℕ) (Q : Fin m → Set X)
    (hQ : ∀ j, MeasurableSet (Q j)) (hF : ∀ j, μ (Q j) ≠ ∞) :
    Continuous (cellCoefficientLp (μ := μ) m Q hQ hF) := by
  unfold cellCoefficientLp
  exact continuous_finset_sum _ (fun j _ => (continuous_apply j).smul continuous_const)

private theorem lp_finset_sum_ae {K : Type*} (s : Finset K) (f : K → Lp ℝ 2 μ) :
    ((∑ j ∈ s, f j : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 μ
  | @insert k s hks ih =>
      rw [Finset.sum_insert hks]
      filter_upwards [Lp.coeFn_add (f k) (∑ j ∈ s, f j), ih] with x hx hx'
      simpa only [Finset.sum_insert hks, Pi.add_apply, hx'] using hx

private theorem cellCoefficientLp_ae_approximation (m : ℕ) (Q : Fin m → Set X)
    (hQ : ∀ j, MeasurableSet (Q j)) (hF : ∀ j, μ (Q j) ≠ ∞) (u : X → ℝ) :
    (cellCoefficientLp (μ := μ) m Q hQ hF (fun j => cellMean (μ := μ) (Q j) u) : X → ℝ)
      =ᵐ[μ] finiteCellApproximation (μ := μ) Q u := by
  let b (j : Fin m) := cellMean (μ := μ) (Q j) u
  let I (j : Fin m) := indicatorConstLp 2 (hQ j) (hF j) (1 : ℝ)
  let F (j : Fin m) := b j • I j
  have hf (j : Fin m) : (F j : X → ℝ) =ᵐ[μ] (Q j).indicator (fun _ => b j) := by
    filter_upwards [Lp.coeFn_smul (b j) (I j), indicatorConstLp_coeFn (hs := hQ j) (hμs := hF j)
      (c := (1 : ℝ)) (p := 2)] with x hx hi
    change F j x = b j * I j x at hx
    rw [hx, hi]
    by_cases h : x ∈ Q j <;> simp [h]
  have he : ∀ᵐ x ∂μ, ∀ j, F j x = (Q j).indicator (fun _ => b j) x :=
    ae_all_iff.2 hf
  change ((∑ j, F j : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] _
  refine (lp_finset_sum_ae Finset.univ F).trans ?_
  filter_upwards [he] with x hx
  exact Finset.sum_congr rfl (fun j _ => hx j)

private theorem lp_dist_sq_of_ae_representatives {u p : X → ℝ} (hU : MemLp u 2 μ)
    (P : Lp ℝ 2 μ) (hP : (P : X → ℝ) =ᵐ[μ] p) :
    dist (hU.toLp u) P ^ 2 = ∫ x, (u x-p x)^2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hU.toLp u) P, hU.coeFn_toLp, hP] with x hs hu hp
  have hS : (hU.toLp u-P : Lp ℝ 2 μ) x = u x-p x := by
    change (hU.toLp u-P : Lp ℝ 2 μ) x = (hU.toLp u) x-P x at hs
    rw [hs, hu, hp]
  rw [real_inner_self_eq_norm_sq, hS, Real.norm_eq_abs, sq_abs]

/-- Genuine finite-rank proof of strong real L² subsequential compactness
from quantitative bounds on the actual cell means. It does not assume
compactness of any embedding or an approximating operator. -/
theorem strongL2_subsequence_of_cell_approximation
    (u : ℕ → X → ℝ) (hU : ∀ k, Measurable (u k))
    (hI : ∀ k, Integrable (fun x => (u k x)^2) μ)
    (A : ℝ) (hA : ∀ k, (∫ x, (u k x)^2 ∂μ) ≤ A)
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ m : ℕ, ∃ Q : Fin m → Set X,
      (∀ j, MeasurableSet (Q j)) ∧ (∀ j, 0 < (μ (Q j)).toReal ∧ μ (Q j) ≠ ∞) ∧
      (∀ k, (∫ x, (u k x-finiteCellApproximation (μ := μ) Q (u k) x)^2 ∂μ) ≤ ε^2)) :
    let U (k : ℕ) : Lp ℝ 2 μ :=
      ((memLp_two_iff_integrable_sq (hU k).aestronglyMeasurable).mpr (hI k)).toLp (u k)
    ∃ ψ : Lp ℝ 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (U ∘ φ) atTop (𝓝 ψ) := by
  let U (k : ℕ) : Lp ℝ 2 μ :=
    ((memLp_two_iff_integrable_sq (hU k).aestronglyMeasurable).mpr (hI k)).toLp (u k)
  have hTot : TotallyBounded (range U) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨m,Q,hQ,hV,hE⟩ := hApprox (ε/3) (by positivity)
    let P := cellCoefficientLp (μ := μ) m Q hQ (fun j => (hV j).2)
    let b (k : ℕ) (j : Fin m) := cellMean (μ := μ) (Q j) (u k)
    let R (j : Fin m) := (A+(μ (Q j)).toReal)/(2*(μ (Q j)).toReal)
    let C : Set (Fin m → ℝ) := univ.pi (fun j => Icc (-(R j)) (R j))
    have hCC : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hPC : IsCompact (P '' C) := hCC.image (cellCoefficientLp_continuous m Q hQ (fun j => (hV j).2))
    have hBC (k : ℕ) : b k ∈ C := by
      intro j _
      exact abs_le.mp (abs_cellMean_le_of_global_sq (hQ j) (hV j).1 (hV j).2
        (u k) (hU k) (hI k) (hA k))
    have hDist (k : ℕ) : dist (U k) (P (b k)) ≤ ε/3 := by
      have hP := cellCoefficientLp_ae_approximation m Q hQ (fun j => (hV j).2) (u k)
      have hD := lp_dist_sq_of_ae_representatives
        ((memLp_two_iff_integrable_sq (hU k).aestronglyMeasurable).mpr (hI k)) (P (b k)) hP
      have hs : (dist (U k) (P (b k)))^2 ≤ (ε/3)^2 := hD.trans_le (hE k)
      exact le_of_sq_le_sq hs (by positivity : 0 ≤ ε/3)
    obtain ⟨S,hSF,hSC⟩ := Metric.totallyBounded_iff.mp hPC.totallyBounded (ε/3) (by positivity)
    refine ⟨S,hSF,?_⟩
    intro y hy
    obtain ⟨k,rfl⟩ := hy
    have hPmem : P (b k) ∈ P '' C := ⟨b k,hBC k,rfl⟩
    obtain ⟨z,hz,hNear⟩ := mem_iUnion₂.mp (hSC hPmem)
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    rw [Metric.mem_ball] at hNear ⊢
    have ht := dist_triangle (U k) (P (b k)) z
    linarith [hDist k]
  have hCompact : IsCompact (closure (range U)) := hTot.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨ψ,_,φ,hφ,hConv⟩ := hCompact.tendsto_subseq (x := U)
    (fun k => subset_closure (mem_range_self k))
  exact ⟨ψ,φ,hφ,hConv⟩

end FermionicCompactness
