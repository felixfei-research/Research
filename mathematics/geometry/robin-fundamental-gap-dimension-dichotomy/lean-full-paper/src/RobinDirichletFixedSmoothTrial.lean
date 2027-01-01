import RobinFixedSmoothTrial
import RobinDirichletPhysicalTrial
import RobinDirichletSmoothDense
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem fixed_dirichlet_smooth_trial_approx (K : CenteredRegion dim) (hd : 0<dim) {E δ : ℝ} (hδ : 0<δ)
    {N : ℕ} (hTrial : RobinDirichletTrial K E N) :
    ∃ f : Fin N→Point dim→ℝ,∃ hf : ∀ i,ContDiff ℝ 1 (f i),
      (∀ i,HasCompactSupport (f i) ∧ tsupport (f i)⊆K.region.carrier) ∧
      (∀ a : Fin N→ℝ,(1-δ)*coefficientEnergy a≤matrixForm (fun i j=>
        ⟪H1Mass K.region (H1SmoothValue K.region (f i) (hf i)),
          H1Mass K.region (H1SmoothValue K.region (f j) (hf j))⟫_ℝ) a) ∧
      (∀ a : Fin N→ℝ,matrixForm (fun i j=>robinBilinear K 0 (H1SmoothValue K.region (f i) (hf i))
        (H1SmoothValue K.region (f j) (hf j))) a≤(E+δ)*coefficientEnergy a) := by
  obtain ⟨u,hu,htrace,hq⟩:=hTrial
  have H (i : Fin N) := dirichlet_weak_H10_smooth_dense K hd (u i) (htrace i)
  choose f hf hsupport ht using H
  let w (n : ℕ) (i : Fin N) := H1SmoothValue K.region (f i n) (hf i n)
  let M (n : ℕ) (i j : Fin N) := ⟪H1Mass K.region (w n i),H1Mass K.region (w n j)⟫_ℝ
  let M₀ (i j : Fin N) := ⟪H1Mass K.region (u i),H1Mass K.region (u j)⟫_ℝ
  let Q (n : ℕ) (i j : Fin N) := robinBilinear K 0 (w n i) (w n j)
  let Q₀ (i j : Fin N) := robinBilinear K 0 (u i) (u j)
  have hm (i j : Fin N) : Tendsto (fun n=>M n i j) atTop (𝓝 (M₀ i j)) :=
    (((H1Mass K.region).continuous.continuousAt.tendsto.comp (ht i)).inner (𝕜:=ℝ)
      ((H1Mass K.region).continuous.continuousAt.tendsto.comp (ht j)))
  have he (i j : Fin N) : Tendsto (fun n=>Q n i j) atTop (𝓝 (Q₀ i j)) :=
    robin_bilinear_tendsto K 0 (fun n=>w n i) (fun n=>w n j) (u i) (u j) (ht i) (ht j)
  obtain ⟨n,hM,hQ⟩ := ((matrix_form_uniform M M₀ hm hδ).and (matrix_form_uniform Q Q₀ he hδ)).exists
  refine ⟨fun i=>f i n,fun i=>hf i n,fun i=>hsupport i n,?_,?_⟩
  · intro a
    have H₀ : matrixForm M₀ a=coefficientEnergy a := by
      rw [←robin_mass_matrix]
      simp only [map_sum,map_smul]
      exact endo_ortho_sum_norm hu a
    have H₁ := abs_le.mp (hM a)
    rw [H₀] at H₁
    change (1-δ)*coefficientEnergy a≤matrixForm (M n) a
    linarith [H₁.1]
  · intro a
    have H₀ : matrixForm Q₀ a≤E*coefficientEnergy a := by
      rw [←robin_form_matrix]
      exact hq a
    have H₁ := (abs_le.mp (hQ a)).2
    change matrixForm (Q n) a≤_
    linarith
#print axioms fixed_dirichlet_smooth_trial_approx
end RobinFull
