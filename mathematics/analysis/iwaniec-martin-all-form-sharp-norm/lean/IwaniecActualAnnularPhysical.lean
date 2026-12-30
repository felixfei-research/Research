import IwaniecActualAnnularSchwartz
import IwaniecActualL2FourierEquiv
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Set Filter Metric Function Real
open scoped SchwartzMap FourierTransform ENNReal Topology
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι
local notation "S" => 𝓢(V,E)

def actualAnnularPhysical (n : ℕ) (f : S) : S :=
  (SchwartzMap.fourierTransformCLE ℂ).symm (actualAnnularSchwartz n (SchwartzMap.fourierTransformCLE ℂ f))

theorem actual_annular_physical_transform (n : ℕ) (f : S) :
    SchwartzMap.fourierTransformCLE ℂ (actualAnnularPhysical n f)=actualAnnularSchwartz n (SchwartzMap.fourierTransformCLE ℂ f) :=
  (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply _

theorem actual_annular_physical_difference (n : ℕ) (f : S) :
    SchwartzMap.fourierTransformCLE ℂ (actualAnnularPhysical n f-f)=
      actualAnnularSchwartz n (SchwartzMap.fourierTransformCLE ℂ f)-SchwartzMap.fourierTransformCLE ℂ f := by
  rw [map_sub,actual_annular_physical_transform]

theorem actual_annular_physical_L2_integral_error (f : S) :
    Tendsto (fun n=>∫ x,‖actualAnnularPhysical n f x-f x‖^2) atTop (𝓝 0) := by
  have hmain := actual_annular_schwartz_power_error (SchwartzMap.fourierTransformCLE ℂ f) 2 (by decide)
  apply hmain.congr'
  filter_upwards [] with n
  let q:= actualAnnularPhysical n f-f
  have h := actual_fourier_vector_norm_square q q.integrable q.continuous
    (SchwartzMap.fourierTransformCLM ℂ q).integrable (q.memLp 2 volume)
    ((SchwartzMap.fourierTransformCLM ℂ q).memLp 2 volume)
  change (∫ x,‖(SchwartzMap.fourierTransformCLE ℂ q) x‖^2)=∫ x,‖q x‖^2 at h
  rw [actual_annular_physical_difference] at h
  exact h

theorem actual_annular_physical_uniform_bound (n : ℕ) (f : S) (x : V) :
    ‖actualAnnularPhysical n f x-f x‖≤
      ∫ ξ,‖actualAnnularSchwartz n (SchwartzMap.fourierTransformCLE ℂ f) ξ-
        (SchwartzMap.fourierTransformCLE ℂ f) ξ‖ := by
  let F : S ≃L[ℂ] S := SchwartzMap.fourierTransformCLE ℂ
  let q := actualAnnularSchwartz n (F f)-F f
  have he : actualAnnularPhysical n f-f=F.symm q := by
    rw [map_sub,F.symm_apply_apply]
    rfl
  change ‖(actualAnnularPhysical n f-f) x‖≤∫ ξ,‖q ξ‖
  rw [he]
  change ‖((SchwartzMap.fourierTransformCLE ℂ).symm q) x‖≤ _
  rw [SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ V) (q:V→E) (-x)

theorem actual_annular_physical_Lp_integral_error (f : S) (p : ℝ) (hp : 2≤p) :
    Tendsto (fun n=>∫ x,‖actualAnnularPhysical n f x-f x‖^p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n=>∫ ξ,‖actualAnnularSchwartz n (SchwartzMap.fourierTransformCLE ℂ f) ξ-
      (SchwartzMap.fourierTransformCLE ℂ f) ξ‖) atTop (𝓝 0) := by
    simpa using actual_annular_schwartz_power_error (SchwartzMap.fourierTransformCLE ℂ f) 1 (by decide)
  have h2 := actual_annular_physical_L2_integral_error f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · exact Eventually.of_forall fun n=>integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  · filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
    have hpoint (x : V) : ‖actualAnnularPhysical n f x-f x‖^p≤‖actualAnnularPhysical n f x-f x‖^2 := by
      rw [← Real.rpow_natCast]
      by_cases hz : ‖actualAnnularPhysical n f x-f x‖=0
      · simp [hz,Real.zero_rpow (by linarith : p≠0)]
      · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) ((actual_annular_physical_uniform_bound n f x).trans hn.le) (by exact_mod_cast hp)
    let q := actualAnnularPhysical n f-f
    have hp0 : 0<p := by linarith
    have hi : Integrable (fun x=>‖q x‖^p) := by
      have h := (q.memLp (ENNReal.ofReal p) volume).integrable_norm_rpow (by simp [hp0]) (by simp)
      simpa [ENNReal.toReal_ofReal hp0.le] using h
    exact integral_mono hi ((q.memLp 2 volume).integrable_norm_pow (by decide)) hpoint

#print axioms IwaniecMartin.actual_annular_physical_transform
#print axioms IwaniecMartin.actual_annular_physical_difference
#print axioms IwaniecMartin.actual_annular_physical_L2_integral_error
#print axioms IwaniecMartin.actual_annular_physical_uniform_bound
#print axioms IwaniecMartin.actual_annular_physical_Lp_integral_error
end IwaniecMartin
