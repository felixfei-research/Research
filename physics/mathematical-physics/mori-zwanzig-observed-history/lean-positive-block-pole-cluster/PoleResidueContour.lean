import PolePerturb
noncomputable section
namespace MZPoleCluster
open Set Metric Complex Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ
open scoped Real

def clusterContour (F : ℂ→Mat) (r : ℝ) : Mat :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0,r), (F z)⁻¹

theorem exact_cluster_contour (F B : ℂ→Mat) (r : ℝ) (hr : 0<r)
    (hB : AnalyticOnNhd ℂ B (closedBall 0 r))
    (he : ∀ z∈sphere 0 r, B z = z • (F z)⁻¹) :
    clusterContour F r = B 0 := by
  unfold clusterContour
  rw [circleIntegral.integral_congr hr.le (g:=fun z => (z-0)⁻¹ • B z)]
  · exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (mem_ball_self hr) hB.continuousOn
      (fun z hz => (hB z (ball_subset_closedBall hz.1)).differentiableAt)
  · intro z hz
    have hs : ‖z‖=r := by simpa [mem_sphere,dist_eq_norm] using hz
    have hn : z ≠ 0 := norm_pos_iff.mp (hs.symm ▸ hr)
    change (F z)⁻¹ = (z-0)⁻¹ • B z
    rw [sub_zero,he z hz,inv_smul_smul₀ hn]

theorem cluster_contour_difference_bound (F G : ℂ→Mat) (r M ε : ℝ)
    (hr : 0<r) (hM : 0≤M) (hε : 0≤ε) (hsmall : M*ε≤1/2)
    (han : ∀ z∈sphere 0 r, (F z).det≠0 ∧ ‖(F z)⁻¹‖≤M ∧ ‖G z-F z‖≤ε)
    (hf : CircleIntegrable (fun z => (F z)⁻¹) 0 r)
    (hg : CircleIntegrable (fun z => (G z)⁻¹) 0 r) :
    ‖clusterContour G r-clusterContour F r‖ ≤
      ‖(2 * π * Complex.I : ℂ)⁻¹‖ * (2*π*r*(2*M^2*ε)) := by
  unfold clusterContour
  rw [← smul_sub,← circleIntegral.integral_sub hg hf,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply circleIntegral.norm_integral_le_of_norm_le_const hr.le
  intro z hz
  obtain ⟨hd,hn,he⟩ := han z hz
  have hN : ‖(F z)⁻¹*(G z-F z)‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hn he (norm_nonneg _) hM).trans hsmall)
  apply (inverse_difference_bound hd hN).2.trans
  gcongr

#print axioms exact_cluster_contour
#print axioms cluster_contour_difference_bound
end MZPoleCluster
