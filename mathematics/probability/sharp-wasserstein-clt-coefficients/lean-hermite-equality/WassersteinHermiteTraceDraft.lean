import WassersteinHermiteQuadraticDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def CubicTensor.UnitCube (K : CubicTensor E) : Prop :=
  ∃ (a : ℝ) (e : E), ‖e‖=1 ∧ ∀ x y z,
    K.form x y z=a*inner ℝ e x * inner ℝ e y * inner ℝ e z

theorem normalize_real_vector (w : E) (hw : w≠0) :
    ‖‖w‖⁻¹ • w‖=1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem CubicTensor.unit_cube_of_linear_cube [Nontrivial E] (K : CubicTensor E)
    (a : ℝ) (l : E →L[ℝ] ℝ) (h : ∀ x y z, K.form x y z=a*l x*l y*l z) :
    K.UnitCube := by
  let w := (InnerProductSpace.toDual ℝ E).symm l
  have hw (x : E) : inner ℝ w x = l x := InnerProductSpace.toDual_symm_apply
  by_cases hz : w=0
  · obtain ⟨u,hu⟩ := exists_ne (0:E)
    refine ⟨0,‖u‖⁻¹ • u,normalize_real_vector u hu,?_⟩
    intro x y z
    simp [h,←hw,hz]
  · let e := ‖w‖⁻¹ • w
    have he (x : E) : l x=‖w‖*inner ℝ e x := by
      rw [←hw]
      simp only [e,real_inner_smul_left]
      rw [←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
    refine ⟨a*‖w‖^3,e,normalize_real_vector w hz,?_⟩
    intro x y z
    rw [h,he x,he y,he z]
    ring

def CubicTensor.traceIn {ι : Type*} [Fintype ι] (K : CubicTensor E)
    (b : OrthonormalBasis ι ℝ E) : E := ∑ i, K.bilin (b i) (b i)

theorem CubicTensor.bilin_of_unit_cube (K : CubicTensor E)
    (a : ℝ) (e : E)
    (h : ∀ x y z, K.form x y z=a*inner ℝ e x * inner ℝ e y * inner ℝ e z) (x y : E) :
    K.bilin x y = (a*inner ℝ e x*inner ℝ e y) • e := by
  apply ext_inner_left ℝ
  intro z
  calc
    inner ℝ z (K.bilin x y) = inner ℝ (K.bilin x y) z := real_inner_comm _ _
    _ = K.form x y z := K.inner_bilin _ _ _
    _ = _ := by rw [h,real_inner_smul_right]; rw [show inner ℝ z e = inner ℝ e z from real_inner_comm _ _]

theorem CubicTensor.trace_of_unit_cube {ι : Type*} [Fintype ι] (K : CubicTensor E)
    (b : OrthonormalBasis ι ℝ E) (a : ℝ) (e : E) (he : ‖e‖=1)
    (h : ∀ x y z, K.form x y z=a*inner ℝ e x * inner ℝ e y * inner ℝ e z) :
    K.traceIn b = a • e := by
  unfold CubicTensor.traceIn
  simp_rw [K.bilin_of_unit_cube a e h,show ∀ t : ℝ, a*t*t=a*t^2 from fun t=>by ring]
  rw [← Finset.sum_smul,←Finset.mul_sum,b.sum_sq_inner_left,he,one_pow,mul_one]

theorem CubicTensor.hermite_of_unit_cube {ι : Type*} [Fintype ι] (K : CubicTensor E)
    (b : OrthonormalBasis ι ℝ E) (a : ℝ) (e : E) (he : ‖e‖=1)
    (h : ∀ x y z, K.form x y z=a*inner ℝ e x * inner ℝ e y * inner ℝ e z) :
    K.hermiteField (K.traceIn b) =
      (fun x=>((a/6)*(inner ℝ e x)^2+(-a/6)) • e) := by
  funext x
  unfold CubicTensor.hermiteField
  rw [K.trace_of_unit_cube b a e he h,K.bilin_of_unit_cube a e h,←sub_smul,smul_smul]
  congr 1
  ring
#print axioms CubicTensor.hermite_of_unit_cube
end WassersteinHermite
