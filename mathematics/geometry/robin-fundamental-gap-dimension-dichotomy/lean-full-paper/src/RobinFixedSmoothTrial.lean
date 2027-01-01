import RobinMatrixTrialPerturb
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_bilinear_tendsto (K : CenteredRegion dim) (b : ℝ) (u v : ℕ→H1 K.region) (U V : H1 K.region)
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n=>robinBilinear K b (u n) (v n)) atTop (𝓝 (robinBilinear K b U V)) := by
  unfold robinBilinear
  apply Tendsto.add
  · apply tendsto_finset_sum
    intro i hi
    let T := (partialMap K.region.carrier i).comp (H1 K.region).subtypeL
    have H := ((T.continuous.continuousAt.tendsto.comp hu).inner (𝕜:=ℝ)
      (T.continuous.continuousAt.tendsto.comp hv))
    exact H
  · exact tendsto_const_nhds.mul (((H1Trace K).continuous.continuousAt.tendsto.comp hu).inner (𝕜:=ℝ)
      ((H1Trace K).continuous.continuousAt.tendsto.comp hv))
theorem fixed_smooth_trial_approx (K : CenteredRegion dim) {b E δ : ℝ} (hδ : 0<δ)
    {N : ℕ} (hTrial : RobinPhysicalTrial K b E N) :
    ∃ f : Fin N→Point dim→ℝ,∃ hf : ∀ i,ContDiff ℝ 1 (f i),
      (∀ a : Fin N→ℝ,(1-δ)*coefficientEnergy a≤matrixForm (fun i j=>
        ⟪H1Mass K.region (H1SmoothValue K.region (f i) (hf i)),
          H1Mass K.region (H1SmoothValue K.region (f j) (hf j))⟫_ℝ) a) ∧
      (∀ a : Fin N→ℝ,matrixForm (fun i j=>robinBilinear K b (H1SmoothValue K.region (f i) (hf i))
        (H1SmoothValue K.region (f j) (hf j))) a≤(E+δ)*coefficientEnergy a) := by
  obtain ⟨u,hu,hq⟩:=hTrial
  have H (i : Fin N) := H1_smooth_dense_sequence K.region (u i)
  choose f hf ht using H
  let w (n : ℕ) (i : Fin N) := H1SmoothValue K.region (f i n) (hf i n)
  let M (n : ℕ) (i j : Fin N) := ⟪H1Mass K.region (w n i),H1Mass K.region (w n j)⟫_ℝ
  let M₀ (i j : Fin N) := ⟪H1Mass K.region (u i),H1Mass K.region (u j)⟫_ℝ
  let Q (n : ℕ) (i j : Fin N) := robinBilinear K b (w n i) (w n j)
  let Q₀ (i j : Fin N) := robinBilinear K b (u i) (u j)
  have hm (i j : Fin N) : Tendsto (fun n=>M n i j) atTop (𝓝 (M₀ i j)) :=
    (((H1Mass K.region).continuous.continuousAt.tendsto.comp (ht i)).inner (𝕜:=ℝ)
      ((H1Mass K.region).continuous.continuousAt.tendsto.comp (ht j)))
  have he (i j : Fin N) : Tendsto (fun n=>Q n i j) atTop (𝓝 (Q₀ i j)) :=
    robin_bilinear_tendsto K b (fun n=>w n i) (fun n=>w n j) (u i) (u j) (ht i) (ht j)
  obtain ⟨n,hM,hQ⟩ := ((matrix_form_uniform M M₀ hm hδ).and (matrix_form_uniform Q Q₀ he hδ)).exists
  refine ⟨fun i=>f i n,fun i=>hf i n,?_,?_⟩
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
#print axioms robin_bilinear_tendsto
#print axioms fixed_smooth_trial_approx
end RobinFull
