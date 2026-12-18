import WiredFinitelySupported
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
open Set Filter Topology Submodule
open scoped ENNReal InnerProductSpace
namespace WiredTransfer

variable {V E : Type*} [DecidableEq V]
abbrev SumHilbert (V E : Type*) := WithLp 2 (L2 V×L2 E)

noncomputable def gradientRange (N : Network V E) : Submodule ℝ (L2 E) :=
  (graph N).map (LinearMap.snd ℝ (L2 V) (L2 E))

noncomputable def wiredSpace (N : Network V E) : Submodule ℝ (L2 E) :=
  (gradientRange N).topologicalClosure

noncomputable instance wiredComplete (N : Network V E) : CompleteSpace (wiredSpace N) :=
  isClosed_closure.completeSpace_coe

noncomputable def wiredProjection (N : Network V E) (y : L2 E) : L2 E :=
  (wiredSpace N).starProjection y

noncomputable def scaledGraph (N : Network V E) (ε : ℝ) : Submodule ℝ (SumHilbert V E) :=
  (graph N).comap (show SumHilbert V E →ₗ[ℝ] (L2 V×L2 E) from
    { toFun:=fun z=>((Real.sqrt ε)⁻¹ • z.fst,z.snd)
      map_add':=fun x y=>by simp [smul_add]
      map_smul':=fun a z=>by simp [smul_comm ((Real.sqrt ε)⁻¹) a] })

theorem scaled_closed (N : Network V E) (ε : ℝ) :
    IsClosed (scaledGraph N ε : Set (SumHilbert V E)) := by
  change IsClosed ((fun z : SumHilbert V E=>((Real.sqrt ε)⁻¹ • z.fst,z.snd)) ⁻¹'
    (graph N : Set (L2 V×L2 E)))
  have hF : Continuous (fun z : SumHilbert V E=>z.fst) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 V) (L2 E)).continuous
  have hS : Continuous (fun z : SumHilbert V E=>z.snd) :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 V) (L2 E)).continuous
  exact (graph_closed N).preimage ((continuous_const.smul hF).prodMk hS)

noncomputable instance scaledComplete (N : Network V E) (ε : ℝ) :
    CompleteSpace (scaledGraph N ε) := (scaled_closed N ε).completeSpace_coe

noncomputable def lifted (N : Network V E) (ε : ℝ) (y : L2 E) : SumHilbert V E :=
  (scaledGraph N ε).starProjection (WithLp.toLp 2 (0,y))

noncomputable def regularized (N : Network V E) (ε : ℝ) (y : L2 E) : L2 E :=
  (lifted N ε y).snd

noncomputable def regularizedPotential (N : Network V E) (ε : ℝ) (y : L2 E) : L2 V :=
  (Real.sqrt ε)⁻¹ • (lifted N ε y).fst

theorem actual_regularized_pair (N : Network V E) (ε : ℝ) (y : L2 E) :
    (regularizedPotential N ε y,regularized N ε y)∈graph N :=
  (scaledGraph N ε).starProjection_apply_mem _

theorem trial_mem_scaled (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (z : L2 V×L2 E) (hz : z∈graph N) :
    WithLp.toLp 2 ((Real.sqrt ε)•z.1,z.2)∈scaledGraph N ε := by
  change ((Real.sqrt ε)⁻¹ • ((Real.sqrt ε) • z.1),z.2)∈graph N
  simpa only [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne',one_smul] using hz

theorem true_weak_shifted_inverse (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (y : L2 E) (z : L2 V×L2 E) (hz : z∈graph N) :
    ε*⟪regularizedPotential N ε y,z.1⟫_ℝ + ⟪regularized N ε y,z.2⟫_ℝ = ⟪y,z.2⟫_ℝ := by
  have H := (scaledGraph N ε).starProjection_inner_eq_zero (WithLp.toLp 2 (0,y))
    _ (trial_mem_scaled N hε z hz)
  change ⟪WithLp.toLp 2 (0,y) - lifted N ε y,
      WithLp.toLp 2 ((Real.sqrt ε)•z.1,z.2)⟫_ℝ=0 at H
  simp only [inner_sub_left,WithLp.prod_inner_apply,WithLp.ofLp_toLp,
    real_inner_smul_right,inner_zero_left,mul_zero,zero_add] at H
  change ⟪y,z.2⟫_ℝ - (Real.sqrt ε*⟪(lifted N ε y).fst,z.1⟫_ℝ+
    ⟪regularized N ε y,z.2⟫_ℝ)=0 at H
  unfold regularizedPotential
  rw [real_inner_smul_left,←mul_assoc]
  have hc : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hs : ε*(Real.sqrt ε)⁻¹=Real.sqrt ε := by
    rw [←div_eq_mul_inv]
    exact (div_eq_iff hc).2 (by rw [←pow_two,Real.sq_sqrt hε.le])
  rw [hs]
  linarith

theorem lifted_error_bound (N : Network V E) {ε : ℝ} (hε : 0<ε)
    (y : L2 E) (z : L2 V×L2 E) (hz : z∈graph N) :
    ‖y-regularized N ε y‖^2 ≤ ε*‖z.1‖^2+‖y-z.2‖^2 := by
  let dest : SumHilbert V E := WithLp.toLp 2 (0,y)
  let T : SumHilbert V E := WithLp.toLp 2 ((Real.sqrt ε)•z.1,z.2)
  have hMin : ‖dest-(scaledGraph N ε).starProjection dest‖ ≤ ‖dest-T‖ := by
    rw [starProjection_minimal]
    let val : scaledGraph N ε → ℝ := fun w=>‖dest-↑w‖
    have hB : BddBelow (range val) := ⟨0,fun _ h=>by
      obtain ⟨w,rfl⟩ := h
      exact norm_nonneg _⟩
    exact ciInf_le hB (⟨T,trial_mem_scaled N hε z hz⟩ : scaledGraph N ε)
  have hh := pow_le_pow_left₀ (norm_nonneg _) hMin 2
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2] at hh
  change ‖0-(lifted N ε y).fst‖^2+‖y-regularized N ε y‖^2 ≤
    ‖0-(Real.sqrt ε)•z.1‖^2+‖y-z.2‖^2 at hh
  rw [zero_sub,zero_sub,norm_neg,norm_neg,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt hε.le] at hh
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hh

end WiredTransfer
