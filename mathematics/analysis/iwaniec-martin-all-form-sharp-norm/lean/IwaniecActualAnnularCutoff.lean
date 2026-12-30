import IwaniecActualCompactSmoothApprox
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Set Metric Filter Function
open scoped ContDiff SchwartzMap ENNReal Topology
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def actualAnnularOuter (n : ℕ) : ContDiffBump (0:V) :=
  ⟨(n:ℝ)+1,(n:ℝ)+2,by positivity,by linarith⟩
def actualAnnularInner (n : ℕ) : ContDiffBump (0:V) :=
  ⟨1/((n:ℝ)+2),1/((n:ℝ)+1),by positivity,by
    apply one_div_lt_one_div_of_lt (by positivity); linarith⟩
def actualAnnularCutoff (n : ℕ) (x : V) : ℝ :=
  actualAnnularOuter (V:=V) n x * (1-actualAnnularInner (V:=V) n x)

theorem actual_annular_cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (actualAnnularCutoff (V:=V) n) := by
  unfold actualAnnularCutoff
  exact (actualAnnularOuter (V:=V) n).contDiff.mul (contDiff_const.sub (actualAnnularInner (V:=V) n).contDiff)

theorem actual_annular_cutoff_bounds (n : ℕ) (x : V) : 0≤actualAnnularCutoff n x ∧ actualAnnularCutoff n x≤1 := by
  unfold actualAnnularCutoff
  have hi : 0≤1-actualAnnularInner (V:=V) n x := sub_nonneg.mpr (actualAnnularInner (V:=V) n).le_one
  refine ⟨mul_nonneg (actualAnnularOuter (V:=V) n).nonneg hi,?_⟩
  calc
    _≤1*(1-actualAnnularInner (V:=V) n x) := mul_le_mul_of_nonneg_right (actualAnnularOuter (V:=V) n).le_one hi
    _≤1 := by simp; exact (actualAnnularInner (V:=V) n).nonneg

theorem actual_annular_cutoff_zero_inner (n : ℕ) (x : V) (hx : ‖x‖≤1/((n:ℝ)+2)) :
    actualAnnularCutoff n x=0 := by
  have hh : x∈closedBall (0:V) (actualAnnularInner (V:=V) n).rIn := by simpa [actualAnnularInner,mem_closedBall,dist_zero_right] using hx
  rw [actualAnnularCutoff,(actualAnnularInner (V:=V) n).one_of_mem_closedBall hh,sub_self,mul_zero]

theorem actual_annular_cutoff_zero_outer (n : ℕ) (x : V) (hx : (n:ℝ)+2≤‖x‖) :
    actualAnnularCutoff n x=0 := by
  have hh : (actualAnnularOuter (V:=V) n).rOut≤dist x 0 := by simpa [actualAnnularOuter,dist_zero_right] using hx
  rw [actualAnnularCutoff,(actualAnnularOuter (V:=V) n).zero_of_le_dist hh,zero_mul]

theorem actual_annular_cutoff_compact (n : ℕ) : HasCompactSupport (actualAnnularCutoff (V:=V) n) := by
  unfold actualAnnularCutoff
  exact (actualAnnularOuter (V:=V) n).hasCompactSupport.mul_right

theorem actual_annular_cutoff_eventually_one (x : V) (hx : x≠0) :
    ∀ᶠ n : ℕ in atTop, actualAnnularCutoff n x=1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max ‖x‖ (‖x‖⁻¹))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  have hn1 : ‖x‖≤(n:ℝ)+1 := by linarith [le_max_left ‖x‖ ‖x‖⁻¹]
  have hn2 : ‖x‖⁻¹≤(n:ℝ)+1 := by linarith [le_max_right ‖x‖ ‖x‖⁻¹]
  have hn3 : 1/((n:ℝ)+1)≤‖x‖ := by
    rw [div_le_iff₀ (by positivity)]
    have hp : 0<‖x‖ := norm_pos_iff.mpr hx
    have h := mul_le_mul_of_nonneg_left hn2 hp.le
    rwa [mul_inv_cancel₀ hp.ne'] at h
  have ho : (actualAnnularOuter (V:=V) n) x=1 := (actualAnnularOuter (V:=V) n).one_of_mem_closedBall (by simpa [actualAnnularOuter,mem_closedBall,dist_zero_right] using hn1)
  have hi : (actualAnnularInner (V:=V) n) x=0 := (actualAnnularInner (V:=V) n).zero_of_le_dist (by simpa [actualAnnularInner,dist_zero_right] using hn3)
  simp [actualAnnularCutoff,ho,hi]

#print axioms IwaniecMartin.actual_annular_cutoff_smooth
#print axioms IwaniecMartin.actual_annular_cutoff_bounds
#print axioms IwaniecMartin.actual_annular_cutoff_zero_inner
#print axioms IwaniecMartin.actual_annular_cutoff_zero_outer
#print axioms IwaniecMartin.actual_annular_cutoff_compact
#print axioms IwaniecMartin.actual_annular_cutoff_eventually_one
end IwaniecMartin
