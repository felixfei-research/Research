import RobinDirichletFixedSmoothTrial
import RobinMovingTrialUpper
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1200000
theorem moving_dirichlet_eigenvalue_upper (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hd : 0<dim) (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆K.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} (hβ0 : ∀ n,0≤β n)
    (k : ℕ) {E : ℝ} (hE : robinDirichletEigenvalue (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) k<E) :
    ∀ᶠ n in atTop,robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n) k≤E := by
  let C₀ : CenteredRegion dim := ⟨K,c,hb₀ (mem_ball_self hr)⟩
  let C (n : ℕ) : CenteredRegion dim := ⟨D n,c,hb n (mem_ball_self hr)⟩
  let lam := robinDirichletEigenvalue C₀ k
  change lam<E at hE
  have hlam : 0≤lam := robin_dirichlet_eigenvalue_nonnegative C₀ k
  have hE0 : 0<E:=hlam.trans_lt hE
  let δ:=min (1/4 : ℝ) ((E-lam)/(4*(1+E)))
  have hδ : 0<δ := by dsimp [δ]; exact lt_min (by norm_num) (div_pos (sub_pos.mpr hE) (by positivity))
  have hδ1 : δ≤1/4 := min_le_left _ _
  have hδ2 : δ≤(E-lam)/(4*(1+E)) := min_le_right _ _
  have hδ3 := (le_div_iff₀ (by positivity : 0<4*(1+E))).mp hδ2
  have hδ4 : (lam+2*δ)/(1-2*δ)≤E := by
    apply (div_le_iff₀ (by linarith : 0<1-2*δ)).mpr
    nlinarith
  have hTrial : RobinDirichletTrial C₀ lam (k+1) := (robin_dirichlet_trial_iff C₀ k hlam).2 le_rfl
  obtain ⟨f,hf,hsupport,hMass,hQ⟩:=fixed_dirichlet_smooth_trial_approx C₀ hd hδ hTrial
  let u (n : ℕ) (i : Fin (k+1)) := H1SmoothValue (D n) (f i) (hf i)
  let v (i : Fin (k+1)) := H1SmoothValue K (f i) (hf i)
  let M (n : ℕ) (i j : Fin (k+1)) := ⟪H1Mass (D n) (u n i),H1Mass (D n) (u n j)⟫_ℝ
  let M₀ (i j : Fin (k+1)) := ⟪H1Mass K (v i),H1Mass K (v j)⟫_ℝ
  let Q (n : ℕ) (i j : Fin (k+1)) := robinBilinear (C n) 0 (u n i) (u n j)
  let Q₀ (i j : Fin (k+1)) := robinBilinear C₀ 0 (v i) (v j)
  have hm (i j : Fin (k+1)) : Tendsto (fun n=>M n i j) atTop (𝓝 (M₀ i j)) :=
    ambient_smooth_mass_inner_converges A D K hDA hKA hD (hf i) (hf j)
  have hq (i j : Fin (k+1)) : Tendsto (fun n=>Q n i j) atTop (𝓝 (Q₀ i j)) :=
    smooth_robin_bilinear_converges A D K hDA hKA hD hr hR hb hb₀ hRadius hRadius₀ h (tendsto_const_nhds (x:=(0:ℝ))) (hf i) (hf j)
  have hSup : ∀ᶠ n in atTop,∀ i,tsupport (f i)⊆(D n).carrier := by
    rw [Filter.eventually_all]
    intro i
    exact hInside _ (hsupport i).1 (hsupport i).2
  filter_upwards [matrix_form_uniform M M₀ hm hδ,matrix_form_uniform Q Q₀ hq hδ,hSup] with n hn hn' hSn
  refine (robin_matrix_trial_perturb (C n) (hβ0 n) k (u n) (show 0<1-2*δ by linarith)
    (show 0≤lam+2*δ by positivity) ?_ ?_).trans hδ4
  · intro a
    change (1-2*δ)*coefficientEnergy a≤matrixForm (M n) a
    have H := (abs_le.mp (hn a)).1
    have H' : (1-δ)*coefficientEnergy a≤matrixForm M₀ a := hMass a
    linarith
  · intro a
    have hzero (i : Fin (k+1)) : H1Trace (C n) (u n i)=0 :=
      interior_smooth_trace_zero (C n) (hf i) (hSn i)
    have hEq : (fun i j=>robinBilinear (C n) (β n) (u n i) (u n j))=Q n := by
      funext i j
      unfold Q robinBilinear
      rw [hzero j,inner_zero_right,mul_zero,add_zero,zero_mul,add_zero]
    rw [hEq]
    change matrixForm (Q n) a≤(lam+2*δ)*coefficientEnergy a
    have H := (abs_le.mp (hn' a)).2
    have H' : matrixForm Q₀ a≤(lam+δ)*coefficientEnergy a := hQ a
    linarith
#print axioms moving_dirichlet_eigenvalue_upper
end RobinFull
