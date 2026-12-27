import FrohlichActualQuadraticPolarization
import FrohlichActualShiftedGraphPhase
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem actual_shifted_fock_int {q:ℕ}(α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q)(t:ℝ):
    actualShiftedFockQ α hα (x+(t:ℂ)•y)=quadInterpolate (actualShiftedFockQ α hα x)
      (actualShiftedFockQ α hα y) (actualShiftedFockQ α hα (x+y)) (actualShiftedFockQ α hα (x-y)) t:=by
  simpa only [one_smul,neg_one_smul,←sub_eq_add_neg] using actual_shifted_Q_interpolate α hα x y t

/-- The actual shifted interaction energy gives an equivalent Hilbert
norm on the entire physical free Fock graph, with the literal complete
domain instead of just a completion of an unidentified core. -/
structure ActualFockEnergy (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(α:ℝ)(hα:0≤α) where
  free:ActualFreeFockGraph ι q

variable {q:ℕ}{α:ℝ}{hα:0≤α}

def actualEnergyEquiv:ActualFockEnergy ι q α hα≃ActualFreeFockGraph ι q where
  toFun:=ActualFockEnergy.free
  invFun:=ActualFockEnergy.mk
  left_inv:=fun x=>by cases x;rfl
  right_inv:=fun _=>rfl

instance actualEnergyAddGroup:AddCommGroup (ActualFockEnergy ι q α hα):=actualEnergyEquiv.addCommGroup
instance actualEnergyModule:Module ℂ (ActualFockEnergy ι q α hα):=actualEnergyEquiv.module ℂ

def actualEnergyInner {q:ℕ}(α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q):ℂ:=
  actualComplexPolar (actualShiftedFockQ α hα) x y

theorem actual_energy_inner_diag (x:ActualFreeFockGraph ι q):
    (actualEnergyInner α hα x x).re=actualShiftedFockQ α hα x:=
  actual_complex_polar_diag (actualShiftedFockQ (ι:=ι) (q:=q) α hα) (actual_shifted_fock_Q_zero (ι:=ι) (q:=q) α hα) (actual_shifted_Q_parallelogram (ι:=ι) (q:=q) α hα) x

instance actualEnergyInnerCore:InnerProductSpace.Core ℂ (ActualFockEnergy ι q α hα) where
  inner:=fun x y=>actualEnergyInner α hα x.free y.free
  conj_inner_symm:=fun x y=>actual_complex_polar_conj (actualShiftedFockQ (ι:=ι) (q:=q) α hα) (actual_shifted_fock_Q_zero (ι:=ι) (q:=q) α hα)
    (actual_shifted_Q_parallelogram (ι:=ι) (q:=q) α hα) (actual_shifted_Q_phase (ι:=ι) (q:=q) α hα) x.free y.free
  re_inner_nonneg:=fun x=>by
    change 0≤(actualEnergyInner α hα x.free x.free).re
    rw [actual_energy_inner_diag]
    exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans (actual_shifted_fock_Q_bounds α hα x.free).1
  add_left:=fun x y z=>actual_complex_polar_add_left (actualShiftedFockQ (ι:=ι) (q:=q) α hα) (actual_shifted_fock_Q_zero (ι:=ι) (q:=q) α hα)
    (actual_shifted_Q_parallelogram (ι:=ι) (q:=q) α hα) x.free y.free z.free
  smul_left:=fun x y a=>actual_complex_polar_smul_left (actualShiftedFockQ (ι:=ι) (q:=q) α hα) (actual_shifted_fock_Q_zero (ι:=ι) (q:=q) α hα)
    (actual_shifted_Q_parallelogram (ι:=ι) (q:=q) α hα) (actual_shifted_fock_int (ι:=ι) (q:=q) α hα) (actual_shifted_Q_phase (ι:=ι) (q:=q) α hα) x.free y.free a
  definite:=fun x hx=>by
    have H:actualShiftedFockQ α hα x.free=0:=by
      rw [←actual_energy_inner_diag]
      exact congrArg Complex.re hx
    have hN:‖x.free‖^2≤0:=by linarith only [(actual_shifted_fock_Q_bounds α hα x.free).1,H]
    apply actualEnergyEquiv.injective
    exact norm_eq_zero.mp (pow_eq_zero (le_antisymm hN (sq_nonneg _)))

instance actualEnergyNormedAddGroup:NormedAddCommGroup (ActualFockEnergy ι q α hα):=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
instance actualEnergyNormedSpace:NormedSpace ℂ (ActualFockEnergy ι q α hα):=
  InnerProductSpace.Core.toNormedSpace
instance actualEnergyInnerProduct:InnerProductSpace ℂ (ActualFockEnergy ι q α hα):=
  InnerProductSpace.ofCore actualEnergyInnerCore

theorem actual_energy_norm_sq (x:ActualFockEnergy ι q α hα):
    ‖x‖^2=actualShiftedFockQ α hα x.free:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact actual_energy_inner_diag x.free

theorem actual_energy_read_bound (x:ActualFockEnergy ι q α hα):‖x.free‖≤2*‖x‖:=by
  have H:=(actual_shifted_fock_Q_bounds α hα x.free).1
  rw [←actual_energy_norm_sq x] at H
  nlinarith only [H,norm_nonneg x,norm_nonneg x.free,sq_nonneg ‖x‖]

theorem actual_energy_encode_bound (x:ActualFreeFockGraph ι q):
    ‖(ActualFockEnergy.mk x:ActualFockEnergy ι q α hα)‖≤Real.sqrt (physicalFormBoundConstant ι α)*‖x‖:=by
  have H:=(actual_shifted_fock_Q_bounds α hα x).2
  rw [←actual_energy_norm_sq (ActualFockEnergy.mk x:ActualFockEnergy ι q α hα)] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,Real.sq_sqrt (physical_form_bound_constant_pos ι α hα).le]
  exact H

def actualEnergyReadLinear:ActualFockEnergy ι q α hα→ₗ[ℂ] ActualFreeFockGraph ι q where
  toFun:=ActualFockEnergy.free
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

def actualEnergyEncodeLinear:ActualFreeFockGraph ι q→ₗ[ℂ] ActualFockEnergy ι q α hα where
  toFun:=ActualFockEnergy.mk
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

def actualEnergyReadCLM:ActualFockEnergy ι q α hα→L[ℂ] ActualFreeFockGraph ι q:=
  actualEnergyReadLinear.mkContinuous 2 actual_energy_read_bound

def actualEnergyEncodeCLM:ActualFreeFockGraph ι q→L[ℂ] ActualFockEnergy ι q α hα:=
  actualEnergyEncodeLinear.mkContinuous (Real.sqrt (physicalFormBoundConstant ι α)) actual_energy_encode_bound

def actualEnergyUniformEquiv:ActualFockEnergy ι q α hα≃ᵤActualFreeFockGraph ι q where
  toEquiv:=actualEnergyEquiv
  uniformContinuous_toFun:=(actualEnergyReadCLM (ι:=ι) (q:=q) (α:=α) (hα:=hα)).uniformContinuous
  uniformContinuous_invFun:=(actualEnergyEncodeCLM (ι:=ι) (q:=q) (α:=α) (hα:=hα)).uniformContinuous

instance actualEnergyComplete:CompleteSpace (ActualFockEnergy ι q α hα):=
  (actualEnergyUniformEquiv (ι:=ι) (q:=q) (α:=α) (hα:=hα)).completeSpace_iff.mpr inferInstance

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_energy_norm_sq
#print axioms NeutralFrohlichFock.actual_energy_encode_bound
#print axioms NeutralFrohlichFock.actualEnergyComplete
