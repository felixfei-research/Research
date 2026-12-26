import LondonActualOddEnergyBilinear
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 20000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ:Measure E} [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {hDim:Module.finrank ℝ E=3}{b:OrthonormalBasis I ℝ E}

/-- A distinct carrier prevents accidental inheritance of the
pointwise function-space topology. The only topology below is the
actual physical energy norm topology. -/
structure LondonEnergyCarrier (μ:Measure E) [IsAddHaarMeasure μ] (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E) where
  core : LondonOddSmoothCore μ hDim b

def londonCarrierEquiv:LondonEnergyCarrier μ hDim b≃LondonOddSmoothCore μ hDim b where
  toFun:=LondonEnergyCarrier.core
  invFun:=LondonEnergyCarrier.mk
  left_inv:=fun f=>by cases f;rfl
  right_inv:=fun _=>rfl

instance londonCarrierAddGroup:AddCommGroup (LondonEnergyCarrier μ hDim b):=londonCarrierEquiv.addCommGroup
instance londonCarrierModule:Module ℝ (LondonEnergyCarrier μ hDim b):=londonCarrierEquiv.module ℝ

instance londonEnergyInnerCore:InnerProductSpace.Core ℝ (LondonEnergyCarrier μ hDim b) where
  inner:=fun f g=>londonCoreBilinear f.core g.core
  conj_inner_symm:=fun f g=>by simpa using london_core_bilinear_symm g.core f.core
  re_inner_nonneg:=fun f=>(actual_london_core_bilinear_definite f.core).1
  add_left:=fun f g h=>london_core_bilinear_add f.core g.core h.core
  smul_left:=fun f g a=>by simpa using london_core_bilinear_smul a f.core g.core
  definite:=fun f h=>by
    have H: f.core=0:=(actual_london_core_bilinear_definite f.core).2 h
    exact londonCarrierEquiv.injective H

instance londonEnergyCoreNormedAddGroup:NormedAddCommGroup (LondonEnergyCarrier μ hDim b):=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
instance londonEnergyCoreNormedSpace:NormedSpace ℝ (LondonEnergyCarrier μ hDim b):=
  InnerProductSpace.Core.toNormedSpace
instance londonEnergyCoreInnerProduct:InnerProductSpace ℝ (LondonEnergyCarrier μ hDim b):=
  InnerProductSpace.ofCore londonEnergyInnerCore

lemma london_core_norm_sq (f:LondonEnergyCarrier μ hDim b):‖f‖^2=londonCoreBilinear f.core f.core:=by
  rw [←real_inner_self_eq_norm_sq]
  rfl

def londonCoreL2 (f:LondonEnergyCarrier μ hDim b):Lp ℝ 2 (μ.prod μ):=(london_core_mass_memLp f.core).toLp f.core.val

def londonCoreL2Linear:LondonEnergyCarrier μ hDim b→ₗ[ℝ] Lp ℝ 2 (μ.prod μ) where
  toFun:=londonCoreL2
  map_add':=fun f g=>by
    unfold londonCoreL2
    exact MemLp.toLp_add (london_core_mass_memLp f.core) (london_core_mass_memLp g.core)
  map_smul':=fun a f=>by
    unfold londonCoreL2
    exact MemLp.toLp_const_smul a (london_core_mass_memLp f.core)

lemma london_core_l2_norm_sq (f:LondonEnergyCarrier μ hDim b):
    ‖londonCoreL2 f‖^2=∫p:E×E,(f.core.val p)^2 ∂μ.prod μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  unfold londonCoreL2
  apply integral_congr_ae
  filter_upwards [(london_core_mass_memLp f.core).coeFn_toLp] with p hp
  rw [hp,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

lemma london_core_l2_bound (f:LondonEnergyCarrier μ hDim b):‖londonCoreL2 f‖≤2*‖f‖:=by
  have H:=london_core_bilinear_coercive f.core
  rw [←london_core_l2_norm_sq f,←london_core_norm_sq f] at H
  nlinarith only [H,norm_nonneg (londonCoreL2 f),norm_nonneg f,mul_nonneg (norm_nonneg (londonCoreL2 f)) (norm_nonneg f)]

def londonCoreL2Continuous:LondonEnergyCarrier μ hDim b→L[ℝ] Lp ℝ 2 (μ.prod μ):=
  (londonCoreL2Linear (μ:=μ) (hDim:=hDim) (b:=b)).mkContinuous (2:ℝ) (london_core_l2_bound (μ:=μ) (hDim:=hDim) (b:=b))


#print axioms london_core_l2_bound
#print axioms londonCoreL2Continuous
end
end LondonLower
