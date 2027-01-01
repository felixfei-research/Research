import RobinSmoothBulkMatrices
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem smooth_robin_bilinear_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {b : ℝ} (hβ : Tendsto β atTop (𝓝 b))
    {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Tendsto (fun n=>robinBilinear (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n)
      (H1SmoothValue (D n) f hf) (H1SmoothValue (D n) g hg)) atTop
      (𝓝 (robinBilinear (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) b (H1SmoothValue K f hf) (H1SmoothValue K g hg))) := by
  unfold robinBilinear
  apply Tendsto.add
  · exact tendsto_finset_sum _ (fun i _=>ambient_smooth_partial_inner_converges A D K hDA hKA hD hf hg i)
  · exact hβ.mul (hausdorff_smooth_trace_inner D K hr hR hb hb₀ hRadius hRadius₀ h hf hg)

theorem robin_form_matrix (K : CenteredRegion dim) (β : ℝ) {N : ℕ}
    (u : Fin N→H1 K.region) (a : Fin N→ℝ) :
    robinActualQ K β (∑ i,a i•u i)=matrixForm (fun i j=>robinBilinear K β (u i) (u j)) a := by
  unfold robinActualQ robinBilinear matrixForm
  have he (p : Fin dim) : ‖partialMap K.region.carrier p (∑ i,a i•u i).val‖^2=
      ∑ i,∑ j,(a i*a j)*⟪partialMap K.region.carrier p (u i).val,partialMap K.region.carrier p (u j).val⟫_ℝ := by
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul]
    exact norm_linear_combination_matrix (fun i=>partialMap K.region.carrier p (u i).val) a
  have ht : ‖H1Trace K (∑ i,a i•u i)‖^2=
      ∑ i,∑ j,(a i*a j)*⟪H1Trace K (u i),H1Trace K (u j)⟫_ℝ := by
    simp only [map_sum,map_smul]
    exact norm_linear_combination_matrix (fun i=>H1Trace K (u i)) a
  simp_rw [he,ht,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring

theorem robin_mass_matrix (K : Region dim) {N : ℕ} (u : Fin N→H1 K) (a : Fin N→ℝ) :
    ‖H1Mass K (∑ i,a i•u i)‖^2=matrixForm (fun i j=>⟪H1Mass K (u i),H1Mass K (u j)⟫_ℝ) a := by
  simp only [map_sum,map_smul]
  exact norm_linear_combination_matrix _ _
#print axioms smooth_robin_bilinear_converges
#print axioms robin_form_matrix
#print axioms robin_mass_matrix
end RobinFull
