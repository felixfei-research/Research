import IwaniecActualAnnularCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped ContDiff SchwartzMap ENNReal Topology
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualAnnularSchwartz (n : ℕ) (f : 𝓢(V,E)) : 𝓢(V,E) :=
  ((actual_annular_cutoff_compact (V:=V) n).smul_right (f':=f)).toSchwartzMap
    ((actual_annular_cutoff_smooth (V:=V) n).smul f.smooth')

@[simp] theorem actual_annular_schwartz_apply (n : ℕ) (f : 𝓢(V,E)) (x : V) :
    actualAnnularSchwartz n f x = actualAnnularCutoff n x • f x := rfl

theorem actual_annular_schwartz_compact (n : ℕ) (f : 𝓢(V,E)) : HasCompactSupport (actualAnnularSchwartz n f) :=
  (actual_annular_cutoff_compact (V:=V) n).smul_right

theorem actual_annular_schwartz_zero_inner (n : ℕ) (f : 𝓢(V,E)) (x : V)
    (hx : ‖x‖≤1/((n:ℝ)+2)) : actualAnnularSchwartz n f x=0 := by
  rw [actual_annular_schwartz_apply,actual_annular_cutoff_zero_inner n x hx,zero_smul]

theorem actual_annular_schwartz_error_le (n : ℕ) (f : 𝓢(V,E)) (x : V) :
    ‖actualAnnularSchwartz n f x-f x‖≤‖f x‖ := by
  have he : actualAnnularSchwartz n f x-f x=(actualAnnularCutoff n x-1) • f x := by
    rw [actual_annular_schwartz_apply,sub_smul,one_smul]
  rw [he,norm_smul,Real.norm_eq_abs]
  have h := actual_annular_cutoff_bounds n x
  have ha : |actualAnnularCutoff n x-1|≤1 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simp)

theorem actual_annular_schwartz_eventually (f : 𝓢(V,E)) (x : V) (hx : x≠0) :
    ∀ᶠ n : ℕ in atTop, actualAnnularSchwartz n f x=f x := by
  filter_upwards [actual_annular_cutoff_eventually_one x hx] with n hn
  simp [actual_annular_schwartz_apply,hn]

theorem actual_annular_schwartz_power_error (f : 𝓢(V,E)) (k : ℕ) (hk : k≠0) :
    Tendsto (fun n=>∫ x, ‖actualAnnularSchwartz n f x-f x‖^k) atTop (𝓝 0) := by
  have hI : Integrable (fun x=>‖f x‖^k) := (f.memLp (k:ℝ≥0∞) volume).integrable_norm_pow hk
  have h := tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun n x=>‖actualAnnularSchwartz n f x-f x‖^k) (f:=fun _ : V=> (0:ℝ))
    (fun x=>‖f x‖^k)
    (fun n=>((actualAnnularSchwartz n f).continuous.sub f.continuous).norm.pow k |>.aestronglyMeasurable)
    hI ?_ ?_
  · simpa using h
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (actual_annular_schwartz_error_le n f x) k
  · have hn : ∀ᵐ x : V ∂volume, x≠0 := by
      rw [ae_iff]
      simpa using (measure_singleton (0:V) (μ:=volume))
    filter_upwards [hn] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [actual_annular_schwartz_eventually f x hx] with n hn'
    simp [hn',hk]

#print axioms IwaniecMartin.actual_annular_schwartz_apply
#print axioms IwaniecMartin.actual_annular_schwartz_compact
#print axioms IwaniecMartin.actual_annular_schwartz_zero_inner
#print axioms IwaniecMartin.actual_annular_schwartz_error_le
#print axioms IwaniecMartin.actual_annular_schwartz_eventually
#print axioms IwaniecMartin.actual_annular_schwartz_power_error
end IwaniecMartin
