import FrohlichActualSuperneutralForm
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

/-- The actual superneutral shifted interaction energy gives an equivalent Hilbert
norm on the entire physical free Fock graph, with the literal complete
domain instead of just a completion of an unidentified core. -/
structure ActualSuperneutralEnergy (ι:Type*)[Fintype ι][DecidableEq ι][Nonempty ι](q:ℕ)(U α:ℝ)(hα:0≤α)(hU:2*α≤U) where
  free:ActualFreeFockGraph ι q

variable {q:ℕ}{U α:ℝ}{hα:0≤α}{hU:2*α≤U}

def actualSuperneutralEnergyEquiv:ActualSuperneutralEnergy ι q U α hα hU≃ActualFreeFockGraph ι q where
  toFun:=ActualSuperneutralEnergy.free
  invFun:=ActualSuperneutralEnergy.mk
  left_inv:=fun x=>by cases x;rfl
  right_inv:=fun _=>rfl

instance actualSuperneutralEnergyAddGroup:AddCommGroup (ActualSuperneutralEnergy ι q U α hα hU):=actualSuperneutralEnergyEquiv.addCommGroup
instance actualSuperneutralEnergyModule:Module ℂ (ActualSuperneutralEnergy ι q U α hα hU):=actualSuperneutralEnergyEquiv.module ℂ

def actualSuperneutralEnergyInner {q:ℕ}(U α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q):ℂ:=
  actualComplexPolar (actualSuperneutralShiftedQ U α hα) x y

theorem actual_superneutral_energy_inner_diag (x:ActualFreeFockGraph ι q):
    (actualSuperneutralEnergyInner U α hα x x).re=actualSuperneutralShiftedQ U α hα x:=
  actual_complex_polar_diag (actualSuperneutralShiftedQ (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_zero (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_parallelogram (ι:=ι) (q:=q) U α hα) x

instance actualSuperneutralEnergyInnerCore:InnerProductSpace.Core ℂ (ActualSuperneutralEnergy ι q U α hα hU) where
  inner:=fun x y=>actualSuperneutralEnergyInner U α hα x.free y.free
  conj_inner_symm:=fun x y=>actual_complex_polar_conj (actualSuperneutralShiftedQ (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_zero (ι:=ι) (q:=q) U α hα)
    (actual_superneutral_Q_parallelogram (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_phase (ι:=ι) (q:=q) U α hα) x.free y.free
  re_inner_nonneg:=fun x=>by
    change 0≤(actualSuperneutralEnergyInner U α hα x.free x.free).re
    rw [actual_superneutral_energy_inner_diag]
    exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans (actual_superneutral_shifted_Q_bounds U α hα hU x.free).1
  add_left:=fun x y z=>actual_complex_polar_add_left (actualSuperneutralShiftedQ (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_zero (ι:=ι) (q:=q) U α hα)
    (actual_superneutral_Q_parallelogram (ι:=ι) (q:=q) U α hα) x.free y.free z.free
  smul_left:=fun x y a=>actual_complex_polar_smul_left (actualSuperneutralShiftedQ (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_zero (ι:=ι) (q:=q) U α hα)
    (actual_superneutral_Q_parallelogram (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_interpolate (ι:=ι) (q:=q) U α hα) (actual_superneutral_Q_phase (ι:=ι) (q:=q) U α hα) x.free y.free a
  definite:=fun x hx=>by
    have H:actualSuperneutralShiftedQ U α hα x.free=0:=by
      rw [←actual_superneutral_energy_inner_diag]
      exact congrArg Complex.re hx
    have hN:‖x.free‖^2≤0:=by linarith only [(actual_superneutral_shifted_Q_bounds U α hα hU x.free).1,H]
    apply actualSuperneutralEnergyEquiv.injective
    exact norm_eq_zero.mp (pow_eq_zero (le_antisymm hN (sq_nonneg _)))

instance actualSuperneutralEnergyNormedAddGroup:NormedAddCommGroup (ActualSuperneutralEnergy ι q U α hα hU):=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ)
instance actualSuperneutralEnergyNormedSpace:NormedSpace ℂ (ActualSuperneutralEnergy ι q U α hα hU):=
  InnerProductSpace.Core.toNormedSpace
instance actualSuperneutralEnergyInnerProduct:InnerProductSpace ℂ (ActualSuperneutralEnergy ι q U α hα hU):=
  InnerProductSpace.ofCore actualSuperneutralEnergyInnerCore

theorem actual_superneutral_energy_norm_sq (x:ActualSuperneutralEnergy ι q U α hα hU):
    ‖x‖^2=actualSuperneutralShiftedQ U α hα x.free:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact actual_superneutral_energy_inner_diag x.free

theorem actual_superneutral_energy_read_bound (x:ActualSuperneutralEnergy ι q U α hα hU):‖x.free‖≤2*‖x‖:=by
  have H:=(actual_superneutral_shifted_Q_bounds U α hα hU x.free).1
  rw [←actual_superneutral_energy_norm_sq x] at H
  nlinarith only [H,norm_nonneg x,norm_nonneg x.free,sq_nonneg ‖x‖]

theorem actual_superneutral_energy_encode_bound (x:ActualFreeFockGraph ι q):
    ‖(ActualSuperneutralEnergy.mk x:ActualSuperneutralEnergy ι q U α hα hU)‖≤Real.sqrt (actualSuperneutralBoundConstant ι U α)*‖x‖:=by
  have H:=(actual_superneutral_shifted_Q_bounds U α hα hU x).2
  rw [←actual_superneutral_energy_norm_sq (ActualSuperneutralEnergy.mk x:ActualSuperneutralEnergy ι q U α hα hU)] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,Real.sq_sqrt (actual_superneutral_bound_constant_pos (ι:=ι) U α hα hU).le]
  exact H

def actualSuperneutralEnergyReadLinear:ActualSuperneutralEnergy ι q U α hα hU→ₗ[ℂ] ActualFreeFockGraph ι q where
  toFun:=ActualSuperneutralEnergy.free
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

def actualSuperneutralEnergyEncodeLinear:ActualFreeFockGraph ι q→ₗ[ℂ] ActualSuperneutralEnergy ι q U α hα hU where
  toFun:=ActualSuperneutralEnergy.mk
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

def actualSuperneutralEnergyReadCLM:ActualSuperneutralEnergy ι q U α hα hU→L[ℂ] ActualFreeFockGraph ι q:=
  actualSuperneutralEnergyReadLinear.mkContinuous 2 actual_superneutral_energy_read_bound

def actualSuperneutralEnergyEncodeCLM:ActualFreeFockGraph ι q→L[ℂ] ActualSuperneutralEnergy ι q U α hα hU:=
  actualSuperneutralEnergyEncodeLinear.mkContinuous (Real.sqrt (actualSuperneutralBoundConstant ι U α)) actual_superneutral_energy_encode_bound

def actualSuperneutralEnergyUniformEquiv:ActualSuperneutralEnergy ι q U α hα hU≃ᵤActualFreeFockGraph ι q where
  toEquiv:=actualSuperneutralEnergyEquiv
  uniformContinuous_toFun:=(actualSuperneutralEnergyReadCLM (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)).uniformContinuous
  uniformContinuous_invFun:=(actualSuperneutralEnergyEncodeCLM (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)).uniformContinuous

instance actualSuperneutralEnergyComplete:CompleteSpace (ActualSuperneutralEnergy ι q U α hα hU):=
  (actualSuperneutralEnergyUniformEquiv (ι:=ι) (q:=q) (U:=U) (α:=α) (hα:=hα) (hU:=hU)).completeSpace_iff.mpr inferInstance

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_superneutral_energy_norm_sq
#print axioms NeutralFrohlichFock.actual_superneutral_energy_encode_bound
#print axioms NeutralFrohlichFock.actualSuperneutralEnergyComplete
