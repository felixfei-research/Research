import ASEPActualFreeAxisOrbitSlice
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem freeTotalMomentum_continuous (n:ℕ):Continuous (freeTotalMomentum (n:=n)):=by
  apply continuous_pi;intro j
  exact continuous_finset_sum _ (fun i _=>continuous_apply (i,j))

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
variable (μ:Measure α) (q:α→UnitTorus2) (hq:Continuous q)
include hq

theorem continuousMultiplier_memLp (f:C(UnitTorus2,ℂ)) (u:Lp ℂ 2 μ):
    MemLp (fun x=>f (q x)*u x) 2 μ:=by
  apply ((Lp.memLp u).const_smul (‖f‖:ℂ)).mono
  · exact (f.continuous.comp hq).aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro x
    rw [norm_mul,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

def continuousMultiplier (f:C(UnitTorus2,ℂ)) (u:Lp ℂ 2 μ):Lp ℂ 2 μ:=
  (continuousMultiplier_memLp μ q hq f u).toLp _
theorem continuousMultiplier_ae (f:C(UnitTorus2,ℂ)) (u:Lp ℂ 2 μ):
    (continuousMultiplier μ q hq f u:α→ℂ)=ᵐ[μ] fun x=>f (q x)*u x:=
  (continuousMultiplier_memLp μ q hq f u).coeFn_toLp

def continuousMultiplierLinear (u:Lp ℂ 2 μ):C(UnitTorus2,ℂ)→ₗ[ℂ] Lp ℂ 2 μ where
  toFun f:=continuousMultiplier μ q hq f u
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [continuousMultiplier_ae μ q hq (f+g) u,
      continuousMultiplier_ae μ q hq f u,continuousMultiplier_ae μ q hq g u,
      Lp.coeFn_add (continuousMultiplier μ q hq f u) (continuousMultiplier μ q hq g u)] with x h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3,ContinuousMap.add_apply,add_mul]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [continuousMultiplier_ae μ q hq (c•f) u,continuousMultiplier_ae μ q hq f u,
      Lp.coeFn_smul c (continuousMultiplier μ q hq f u)] with x h1 h2 h3
    simp only [RingHom.id_apply];rw [h1,h3,Pi.smul_apply,h2,ContinuousMap.smul_apply]
    simp [smul_eq_mul,mul_assoc]

theorem continuousMultiplier_norm (u:Lp ℂ 2 μ) (f:C(UnitTorus2,ℂ)):
    ‖continuousMultiplierLinear μ q hq u f‖≤‖u‖*‖f‖:=by
  have h:‖continuousMultiplier μ q hq f u‖≤‖(‖f‖:ℂ)•u‖:=by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [continuousMultiplier_ae μ q hq f u,Lp.coeFn_smul (‖f‖:ℂ) u] with x h1 h2
    rw [h1,h2,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
  change ‖continuousMultiplier μ q hq f u‖≤_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_comm] at h
  exact h

def continuousMultiplierCLM (u:Lp ℂ 2 μ):C(UnitTorus2,ℂ)→L[ℂ] Lp ℂ 2 μ:=
  (continuousMultiplierLinear μ q hq u).mkContinuous ‖u‖ (continuousMultiplier_norm μ q hq u)

#print axioms continuousMultiplierCLM
end
end ASEPTwoPin
