import RobinConstantH1
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
def H1Mean (K : Region dim) (u : H1 K) : ℝ :=
  ⟪constantBulk K,H1Mass K u⟫_ℝ/‖constantBulk K‖^2
def H1Fluctuation (K : Region dim) (u : H1 K) : H1 K := u-H1Mean K u•constantH1 K
theorem H1_fluctuation_mean_zero (K : Region dim) (u : H1 K) :
    ⟪constantBulk K,H1Mass K (H1Fluctuation K u)⟫_ℝ=0 := by
  unfold H1Fluctuation H1Mean
  rw [map_sub,map_smul,constant_H1_mass,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (sq_pos_of_pos (constant_bulk_pos K)).ne',sub_self]
theorem H1_decomposition (K : Region dim) (u : H1 K) :
    u=H1Mean K u•constantH1 K+H1Fluctuation K u := by unfold H1Fluctuation; abel
theorem H1_fluctuation_partial (K : Region dim) (u : H1 K) (i : Fin dim) :
    partialMap K.carrier i (H1Fluctuation K u).val=partialMap K.carrier i u.val := by
  unfold H1Fluctuation
  simp only [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,constant_H1_partial,smul_zero,sub_zero]
theorem H1_fluctuation_mass_sq (K : Region dim) (u : H1 K) :
    ‖H1Mass K u‖^2=(H1Mean K u)^2*‖constantBulk K‖^2+‖H1Mass K (H1Fluctuation K u)‖^2 := by
  have H := congrArg (fun z=>‖H1Mass K z‖^2) (H1_decomposition K u)
  change ‖H1Mass K u‖^2=‖H1Mass K (H1Mean K u•constantH1 K+H1Fluctuation K u)‖^2 at H
  rw [map_add,map_smul,constant_H1_mass,norm_add_sq_real,real_inner_smul_left,H1_fluctuation_mean_zero,mul_zero,mul_zero,add_zero,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at H
  exact H
theorem H1_fluctuation_trace_sq (K : CenteredRegion dim) (u : H1 K.region) :
    ‖H1Trace K u‖^2=(H1Mean K.region u)^2*‖H1Trace K (constantH1 K.region)‖^2+
      2*H1Mean K.region u*⟪H1Trace K (constantH1 K.region),H1Trace K (H1Fluctuation K.region u)⟫_ℝ+
      ‖H1Trace K (H1Fluctuation K.region u)‖^2 := by
  have H := congrArg (fun z=>‖H1Trace K z‖^2) (H1_decomposition K.region u)
  change ‖H1Trace K u‖^2=‖H1Trace K (H1Mean K.region u•constantH1 K.region+H1Fluctuation K.region u)‖^2 at H
  rw [map_add,map_smul,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at H
  linarith
#print axioms H1_fluctuation_mean_zero
#print axioms H1_decomposition
#print axioms H1_fluctuation_partial
#print axioms H1_fluctuation_mass_sq
#print axioms H1_fluctuation_trace_sq
end RobinFull
