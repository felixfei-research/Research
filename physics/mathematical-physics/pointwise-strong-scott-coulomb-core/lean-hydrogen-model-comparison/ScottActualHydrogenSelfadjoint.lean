import ScottActualHydrogenOperator

namespace ScottKinetic
noncomputable section
open ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=ℂ) (d:=3)
set_option maxHeartbeats 700000

theorem hydrogen_coulomb_symmetric (c:X)(u v:(B).domain):
    ⟪hydrogenCoulombMap c u,(v:L)⟫_ℂ=⟪(u:L),hydrogenCoulombMap c v⟫_ℂ:=by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hydrogen_coulomb_map_ae c u,hydrogen_coulomb_map_ae c v] with x hx hy
  rw [hx,hy]
  change ⟪(tagHardyWeight 0 c x:ℂ) • (u:L) x,(v:L) x⟫_ℂ=
    ⟪(u:L) x,(tagHardyWeight 0 c x:ℂ) • (v:L) x⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem hydrogen_coulomb_relative (c:X)(u:(B).domain){ε:ℝ}(hε:0<ε):
    ‖hydrogenCoulombMap c u‖≤ε*‖B u‖+ε⁻¹*‖(u:L)‖:=by
  have h:=hydrogen_tag_hardy u c
  have he:‖hydrogenCoulombMap c u‖^2=∫ x:X,‖tagHardyWeight 0 c x • (u:L) x‖^2:=l2_norm_sq_physical _ h.1
  have hh:=h.2.trans (mul_le_mul_of_nonneg_left (re_inner_le_norm (𝕜:=ℂ) (u:L) (B u)) (by norm_num))
  rw [←he] at hh
  have hsq:(ε*‖B u‖)*(ε⁻¹*‖(u:L)‖)=‖(u:L)‖*‖B u‖:=by field_simp [hε.ne']
  have hN:0≤ε*‖B u‖+ε⁻¹*‖(u:L)‖:=by positivity
  have hsq':‖hydrogenCoulombMap c u‖^2≤(ε*‖B u‖+ε⁻¹*‖(u:L)‖)^2:=by
    nlinarith only [hh,hsq,sq_nonneg (ε*‖B u‖-ε⁻¹*‖(u:L)‖)]
  exact le_of_pow_le_pow_left₀ two_ne_zero hN hsq'

/-- The literal H² one-center Hamiltonian itself is self-adjoint,
not merely a formal expression for an eigenfunction. -/
theorem actual_hydrogen_hamiltonian_selfadjoint (z:ℝ)(c:X):
    IsSelfAdjoint (actualHydrogenHamiltonian z c):=by
  let ε:ℝ:=(2*(|z|+1))⁻¹
  have hε:0<ε:=by dsimp [ε];positivity
  have hsmall:|z| *ε<1:=by dsimp [ε];rw [←div_eq_mul_inv];exact (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg z])
  have hV:∀ u v:(B).domain,
    ⟪((-(z:ℂ)) • hydrogenCoulombMap c) u,(v:L)⟫_ℂ=
    ⟪(u:L),((-(z:ℂ)) • hydrogenCoulombMap c) v⟫_ℂ:=by
    intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,hydrogen_coulomb_symmetric,
      map_neg,Complex.conj_ofReal]
  apply actual_kato_rellich_positive_base B actual_free_kinetic_selfadjoint actual_free_kinetic_nonnegative
    _ hV (mul_nonneg (abs_nonneg z) hε.le) hsmall (mul_nonneg (abs_nonneg z) (inv_nonneg.mpr hε.le))
  intro u
  rw [LinearMap.smul_apply,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤|z| *(ε*‖B u‖+ε⁻¹*‖(u:L)‖):=mul_le_mul_of_nonneg_left (hydrogen_coulomb_relative c u hε) (abs_nonneg z)
    _=_:=by ring

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_coulomb_symmetric
#print axioms ScottKinetic.hydrogen_coulomb_relative
#print axioms ScottKinetic.actual_hydrogen_hamiltonian_selfadjoint
