import RobinInwardDilation
import RobinMollifierStrong
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ}
set_option maxHeartbeats 900000
theorem global_dilation_memLp {f : Point dim→ℝ} (hf : MemLp f 2 volume)
    (c : Point dim) {s : ℝ} (hs : 0<s) : MemLp (f∘dilation c s) 2 volume := by
  apply MemLp.comp_of_map _ (dilation_continuous c s).measurable.aemeasurable
  rw [dilation_volume c hs]
  exact hf.smul_measure ENNReal.ofReal_ne_top
def globalDilationLp (c : Point dim) (s : ℝ) (hs : 0<s) (f : Lp ℝ 2 (volume:Measure (Point dim))) :
    Lp ℝ 2 (volume:Measure (Point dim)) :=
  (global_dilation_memLp (Lp.memLp f) c hs).toLp (f∘dilation c s)
theorem global_dilation_ae (c : Point dim) (s : ℝ) (hs : 0<s) (f : Lp ℝ 2 (volume:Measure (Point dim))) :
    (globalDilationLp c s hs f:Point dim→ℝ)=ᵐ[volume] f∘dilation c s :=
  (global_dilation_memLp (Lp.memLp f) c hs).coeFn_toLp
theorem global_dilation_qmp (c : Point dim) (s : ℝ) (hs : 0<s) :
    Measure.QuasiMeasurePreserving (dilation c s) (volume:Measure (Point dim)) volume := by
  refine ⟨(dilation_continuous c s).measurable,?_⟩
  rw [dilation_volume c hs]
  exact Measure.smul_absolutelyContinuous
theorem global_dilation_norm_sq (c : Point dim) (s : ℝ) (hs : 0<s) (f : Lp ℝ 2 (volume:Measure (Point dim))) :
    ‖globalDilationLp c s hs f‖^2=(s^dim)⁻¹*‖f‖^2 := by
  rw [endo_Lp_norm_sq,endo_Lp_norm_sq]
  have hAE:=global_dilation_ae c s hs f
  have H : (∫ z,(globalDilationLp c s hs f z)^2)=∫ z,(f (dilation c s z))^2 := integral_congr_ae (hAE.pow_const 2)
  rw [H,←integral_map (f:=fun z=>f z^2) (dilation_continuous c s).measurable.aemeasurable]
  · rw [dilation_volume c hs,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le _)),smul_eq_mul]
  · exact (((Lp.memLp f).aestronglyMeasurable.pow 2).mono_ac (global_dilation_qmp c s hs).absolutelyContinuous)
theorem global_dilation_sub (c : Point dim) (s : ℝ) (hs : 0<s) (f g : Lp ℝ 2 (volume:Measure (Point dim))) :
    globalDilationLp c s hs (f-g)=globalDilationLp c s hs f-globalDilationLp c s hs g := by
  apply Lp.ext
  have H := (global_dilation_qmp c s hs).ae_eq_comp (Lp.coeFn_sub f g)
  filter_upwards [global_dilation_ae c s hs (f-g),global_dilation_ae c s hs f,global_dilation_ae c s hs g,
    Lp.coeFn_sub (globalDilationLp c s hs f) (globalDilationLp c s hs g),H] with z h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h2,h3]
  exact h5
theorem global_dilation_contract (c : Point dim) (s : ℝ) (hs : 0<s) (h1 : 1≤s)
    (f : Lp ℝ 2 (volume:Measure (Point dim))) : ‖globalDilationLp c s hs f‖≤‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [global_dilation_norm_sq]
  have h : (s^dim)⁻¹≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖f‖)
#print axioms global_dilation_memLp
#print axioms global_dilation_qmp
#print axioms global_dilation_norm_sq
#print axioms global_dilation_sub
#print axioms global_dilation_contract
end RobinFull
