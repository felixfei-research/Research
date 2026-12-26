import LondonActualAtomicShellGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 14000000
set_option linter.unusedSectionVars false
variable {E:Type*} [MeasurableSpace E] (μ:Measure E)
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma london_bounded_scalar_multiplier_memLp (χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C)(u:Lp F 2 μ):
    MemLp (fun x:E=>χ x•u x) 2 μ:=by
  apply ((Lp.memLp u).const_smul C).mono (hχ.aestronglyMeasurable.smul (Lp.memLp u).1)
  filter_upwards [] with x
  rw [norm_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

def londonBoundedScalarL2 (χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C)(u:Lp F 2 μ):Lp F 2 μ:=
  (london_bounded_scalar_multiplier_memLp μ χ hχ hC hB u).toLp _

lemma london_bounded_scalar_l2_norm (χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C)(u:Lp F 2 μ):
    ‖londonBoundedScalarL2 μ χ hχ hC hB u‖≤C*‖u‖:=by
  have h1:‖londonBoundedScalarL2 μ χ hχ hC hB u‖≤‖C•u‖:=by
    unfold londonBoundedScalarL2
    rw [Lp.norm_toLp,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp (C•u)).2.ne
    apply eLpNorm_mono_ae
    filter_upwards [Lp.coeFn_smul C u] with x hx
    rw [norm_smul,hx,Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] at h1
  exact h1

def londonBoundedScalarL2Linear (χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C):Lp F 2 μ→ₗ[ℝ] Lp F 2 μ where
  toFun:=londonBoundedScalarL2 μ χ hχ hC hB
  map_add':=by
    intro u v
    apply Lp.ext
    unfold londonBoundedScalarL2
    filter_upwards [(london_bounded_scalar_multiplier_memLp μ χ hχ hC hB (u+v)).coeFn_toLp,
      (london_bounded_scalar_multiplier_memLp μ χ hχ hC hB u).coeFn_toLp,
      (london_bounded_scalar_multiplier_memLp μ χ hχ hC hB v).coeFn_toLp,Lp.coeFn_add u v,
      Lp.coeFn_add ((london_bounded_scalar_multiplier_memLp μ χ hχ hC hB u).toLp _) ((london_bounded_scalar_multiplier_memLp μ χ hχ hC hB v).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h2,h3,h4,h5,Pi.add_apply,smul_add]
  map_smul':=by
    intro a u
    apply Lp.ext
    unfold londonBoundedScalarL2
    filter_upwards [(london_bounded_scalar_multiplier_memLp μ χ hχ hC hB (a•u)).coeFn_toLp,
      (london_bounded_scalar_multiplier_memLp μ χ hχ hC hB u).coeFn_toLp,Lp.coeFn_smul a u,
      Lp.coeFn_smul a ((london_bounded_scalar_multiplier_memLp μ χ hχ hC hB u).toLp _)] with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,smul_smul,smul_smul,mul_comm]

def londonBoundedScalarCLM (χ:E→ℝ)(hχ:Measurable χ){C:ℝ}(hC:0≤C)(hB:∀x,|χ x|≤C):Lp F 2 μ→L[ℝ] Lp F 2 μ:=
  (londonBoundedScalarL2Linear μ χ hχ hC hB).mkContinuous C (london_bounded_scalar_l2_norm μ χ hχ hC hB)

lemma london_bounded_vector_multiplier_memLp (V:E→F)(hV:AEStronglyMeasurable V μ){C:ℝ}(hC:0≤C)(hB:∀x,‖V x‖≤C)(u:Lp ℝ 2 μ):
    MemLp (fun x:E=>u x•V x) 2 μ:=by
  apply ((Lp.memLp u).const_smul C).mono ((Lp.memLp u).1.smul hV)
  filter_upwards [] with x
  rw [norm_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs C,abs_of_nonneg hC]
  exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg (u x))).trans_eq (mul_comm |u x| C)

def londonBoundedVectorL2 (V:E→F)(hV:AEStronglyMeasurable V μ){C:ℝ}(hC:0≤C)(hB:∀x,‖V x‖≤C)(u:Lp ℝ 2 μ):Lp F 2 μ:=
  (london_bounded_vector_multiplier_memLp μ V hV hC hB u).toLp _

lemma london_bounded_vector_l2_norm (V:E→F)(hV:AEStronglyMeasurable V μ){C:ℝ}(hC:0≤C)(hB:∀x,‖V x‖≤C)(u:Lp ℝ 2 μ):
    ‖londonBoundedVectorL2 μ V hV hC hB u‖≤C*‖u‖:=by
  have h1:‖londonBoundedVectorL2 μ V hV hC hB u‖≤‖C•u‖:=by
    unfold londonBoundedVectorL2
    rw [Lp.norm_toLp,Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.memLp (C•u)).2.ne
    apply eLpNorm_mono_ae
    filter_upwards [Lp.coeFn_smul C u] with x hx
    rw [norm_smul,hx,Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs C,abs_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg (u x))).trans_eq (mul_comm |u x| C)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] at h1
  exact h1

def londonBoundedVectorL2Linear (V:E→F)(hV:AEStronglyMeasurable V μ){C:ℝ}(hC:0≤C)(hB:∀x,‖V x‖≤C):Lp ℝ 2 μ→ₗ[ℝ] Lp F 2 μ where
  toFun:=londonBoundedVectorL2 μ V hV hC hB
  map_add':=by
    intro u v
    apply Lp.ext
    unfold londonBoundedVectorL2
    filter_upwards [(london_bounded_vector_multiplier_memLp μ V hV hC hB (u+v)).coeFn_toLp,
      (london_bounded_vector_multiplier_memLp μ V hV hC hB u).coeFn_toLp,
      (london_bounded_vector_multiplier_memLp μ V hV hC hB v).coeFn_toLp,Lp.coeFn_add u v,
      Lp.coeFn_add ((london_bounded_vector_multiplier_memLp μ V hV hC hB u).toLp _) ((london_bounded_vector_multiplier_memLp μ V hV hC hB v).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h2,h3,h4,h5,Pi.add_apply,add_smul]
  map_smul':=by
    intro a u
    apply Lp.ext
    unfold londonBoundedVectorL2
    filter_upwards [(london_bounded_vector_multiplier_memLp μ V hV hC hB (a•u)).coeFn_toLp,
      (london_bounded_vector_multiplier_memLp μ V hV hC hB u).coeFn_toLp,Lp.coeFn_smul a u,
      Lp.coeFn_smul a ((london_bounded_vector_multiplier_memLp μ V hV hC hB u).toLp _)] with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,smul_smul]
    rfl

def londonBoundedVectorCLM (V:E→F)(hV:AEStronglyMeasurable V μ){C:ℝ}(hC:0≤C)(hB:∀x,‖V x‖≤C):Lp ℝ 2 μ→L[ℝ] Lp F 2 μ:=
  (londonBoundedVectorL2Linear μ V hV hC hB).mkContinuous C (london_bounded_vector_l2_norm μ V hV hC hB)

#print axioms london_bounded_scalar_l2_norm
#print axioms london_bounded_vector_l2_norm
end
end LondonLower
