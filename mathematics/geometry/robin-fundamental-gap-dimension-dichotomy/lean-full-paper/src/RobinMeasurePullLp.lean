import RobinScaleMeasureInverse
import Mathlib.MeasureTheory.Function.LpSpace.Basic
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
set_option maxHeartbeats 1500000

theorem measure_pull_memLp (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) {f : X→ℝ} (hf : MemLp f 2 μ) :
    MemLp (f ∘ T) 2 ν := by
  have H := hf.smul_measure (c:=ENNReal.ofReal C) ENNReal.ofReal_ne_top
  rw [←hmap] at H
  exact H.comp_of_map hm.aemeasurable

def measurePullLp (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) (u : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  (measure_pull_memLp μ ν T hm hC hmap (Lp.memLp u)).toLp (u ∘ T)

theorem measure_pull_ae (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) (u : Lp ℝ 2 μ) :
    (measurePullLp μ ν T hm hC hmap u:Y→ℝ)=ᵐ[ν] u ∘ T :=
  (measure_pull_memLp μ ν T hm hC hmap (Lp.memLp u)).coeFn_toLp

theorem measure_pull_congr (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hmap : Measure.map T ν=ENNReal.ofReal C • μ)
    {f g : X→ℝ} (h : f=ᵐ[μ]g) : f ∘ T=ᵐ[ν]g ∘ T := by
  have hAc : Measure.map T ν ≪ μ := by rw [hmap]; exact Measure.smul_absolutelyContinuous
  exact (show Measure.QuasiMeasurePreserving T ν μ from ⟨hm,hAc⟩).ae_eq_comp h

theorem measure_pull_norm_sq (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) (u : Lp ℝ 2 μ) :
    ‖measurePullLp μ ν T hm hC hmap u‖^2=C*‖u‖^2 := by
  rw [EndoConnected.endo_Lp_norm_sq,EndoConnected.endo_Lp_norm_sq]
  rw [integral_congr_ae ((measure_pull_ae μ ν T hm hC hmap u).mono fun z hz=>congrArg (fun t : ℝ=>t^2) hz)]
  have H : AEStronglyMeasurable (fun z=>u z^2) (Measure.map T ν) := by
    rw [hmap]
    exact ((Lp.aestronglyMeasurable u).pow 2).smul_measure (c:=ENNReal.ofReal C)
  change (∫ z,u (T z)^2 ∂ν)=C*∫ z,u z^2 ∂μ
  rw [←integral_map hm.aemeasurable H,hmap,integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul]

def measurePullLinear (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun := measurePullLp μ ν T hm hC hmap
  map_add' := by
    intro u v
    unfold measurePullLp
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact measure_pull_congr μ ν T hm hmap (Lp.coeFn_add u v)
  map_smul' := by
    intro a u
    unfold measurePullLp
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact measure_pull_congr μ ν T hm hmap (Lp.coeFn_smul a u)

def measurePullCLM (μ : Measure X) (ν : Measure Y) (T : Y→X)
    (hm : Measurable T) {C : ℝ} (hC : 0≤C)
    (hmap : Measure.map T ν=ENNReal.ofReal C • μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (measurePullLinear μ ν T hm hC hmap).mkContinuous (Real.sqrt C) (fun u=>by
    change ‖measurePullLp μ ν T hm hC hmap u‖≤Real.sqrt C*‖u‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [measure_pull_norm_sq,mul_pow,Real.sq_sqrt hC])

#print axioms measure_pull_norm_sq
#print axioms measurePullCLM
end RobinFull
