import PolePerturb
noncomputable section
namespace MZPoleCluster
open Set Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Mat" => Matrix I I ℂ

theorem no_spurious_uniform (K : Set ℂ) (hK : IsCompact K)
    (F : ℂ→Mat) (hf : ContinuousOn F K) (hn : ∀ z∈K, (F z).det≠0) :
    ∃ ε>0, ∀ G : ℂ→Mat, (∀ z∈K, ‖G z-F z‖<ε) → ∀ z∈K, (G z).det≠0 := by
  let U : Set Mat := {A | A.det≠0}
  have D : Continuous (fun A : Mat => A.det) :=
    continuous_id.matrix_det
  have hU : IsOpen U := isOpen_ne_fun D continuous_const
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn hf
  have hsub : F '' K ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact hn z hz
  obtain ⟨ε,hε,hball⟩ := hFK.exists_thickening_subset_open hU hsub
  refine ⟨ε,hε,?_⟩
  intro G hg z hz
  apply hball
  rw [Metric.thickening_eq_biUnion_ball]
  exact mem_iUnion₂.mpr ⟨F z,mem_image_of_mem F hz, by simpa [Metric.mem_ball,dist_eq_norm] using hg z hz⟩

#print axioms no_spurious_uniform
end MZPoleCluster
