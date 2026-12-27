import ScottActualHydrogenOperator

namespace ScottKinetic
noncomputable section
open ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap FourierTransform
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=ℂ) (d:=3)
set_option maxHeartbeats 900000

def hydrogenScaledCenter (a:ℝ)(b c:X):X:=b+a⁻¹ • c

theorem hydrogen_weight_affine {a:ℝ}(ha:0<a)(b c x:X):
    tagHardyWeight 0 c (affineCoordinate a b x)=a⁻¹*tagHardyWeight 0 (hydrogenScaledCenter a b c) x:=by
  have he:affineCoordinate a b x-c=a • (x-hydrogenScaledCenter a b c):=by
    unfold affineCoordinate hydrogenScaledCenter
    simp [smul_sub,smul_add,smul_smul,ha.ne',sub_sub]
  unfold tagHardyWeight coulombR
  rw [zero_pow (by norm_num),zero_add,zero_add,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),he,norm_smul,
    Real.norm_of_nonneg ha.le]
  rw [one_div,one_div,mul_inv]

/-- Exact conjugation of the literal one-body nuclear Hamiltonian.
The scaled charge is az and the energy scales by a². -/
theorem actual_hydrogen_affine_graph (z:ℝ)(c:X){a:ℝ}(ha:0<a)(b:X)
    (u:(actualHydrogenHamiltonian z c).domain):
    let U:=affineL2Unitary (H:=ℂ) ha b
    (U (u:L),(a^2:ℂ) • U (actualHydrogenHamiltonian z c u))∈
      (actualHydrogenHamiltonian (a*z) (hydrogenScaledCenter a b c)).graph:=by
  intro U
  let v₀:(B).domain:=⟨(u:L),u.property⟩
  obtain ⟨v,hv⟩:=(B).mem_graph_iff.mp (actual_affine_free_graph ha b v₀)
  change (v:L)=U (u:L) ∧ B v=(a^2:ℂ) • U (B v₀) at hv
  let P:=hydrogenCoulombMap c
  let Q:=hydrogenCoulombMap (hydrogenScaledCenter a b c)
  have hp:Q v=(a:ℂ) • U (P v₀):=by
    apply Lp.ext
    have h0:=hydrogen_coulomb_map_ae (hydrogenScaledCenter a b c) v
    have h1:=hydrogen_coulomb_map_ae c v₀
    have h2:=affine_unitary_ae ha b (u:L)
    have h3:=affine_unitary_ae ha b (P v₀)
    have h4:=Lp.coeFn_smul (a:ℂ) (U (P v₀))
    filter_upwards [h0,(affine_coordinate_quasi ha b).ae_eq_comp h1,h2,h3,h4] with x h0 h1 h2 h3 h4
    change Q v x=tagHardyWeight 0 (hydrogenScaledCenter a b c) x • (v:L) x at h0
    change P v₀ (affineCoordinate a b x)=tagHardyWeight 0 c (affineCoordinate a b x) • (u:L) (affineCoordinate a b x) at h1
    rw [h0,h4,Pi.smul_apply,h3,h1,hv.1,h2,hydrogen_weight_affine ha]
    change (tagHardyWeight 0 (hydrogenScaledCenter a b c) x:ℂ)*
      ((affineAmplitude a 3:ℂ)*(u:L) (affineCoordinate a b x))=
      (a:ℂ)*((affineAmplitude a 3:ℂ)*(((a⁻¹*tagHardyWeight 0 (hydrogenScaledCenter a b c) x:ℝ):ℂ)*(u:L) (affineCoordinate a b x)))
    push_cast
    field_simp [ha.ne']
  refine (actualHydrogenHamiltonian (a*z) (hydrogenScaledCenter a b c)).mem_graph_iff.mpr ⟨v,hv.1,?_⟩
  change B v+(-(↑(a*z):ℂ)) • Q v=(a^2:ℂ) • U (B v₀+(-(z:ℂ)) • P v₀)
  rw [hv.2,hp,map_add,map_smul,smul_add,smul_smul,smul_smul]
  congr 1
  congr 1
  push_cast
  ring

theorem actual_hydrogen_affine_eigen (z:ℝ)(c:X){a:ℝ}(ha:0<a)(b:X)(μ:ℝ)
    (u:(actualHydrogenHamiltonian z c).domain)
    (he:actualHydrogenHamiltonian z c u=(-(μ:ℂ)) • (u:L)):
    let H:=actualHydrogenHamiltonian (a*z) (hydrogenScaledCenter a b c)
    ∃ v:H.domain,(v:L)=affineL2Unitary ha b (u:L) ∧ H v=(-(↑(a^2*μ):ℂ)) • (v:L):=by
  intro H
  obtain ⟨v,hv,hE⟩:=H.mem_graph_iff.mp (actual_hydrogen_affine_graph z c ha b u)
  change (v:L)=affineL2Unitary ha b (u:L) at hv
  refine ⟨v,hv,?_⟩
  change H v=(a^2:ℂ) • affineL2Unitary ha b (actualHydrogenHamiltonian z c u) at hE
  rw [hE,he,map_smul,←hv,smul_smul]
  congr 1
  push_cast
  ring

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_weight_affine
#print axioms ScottKinetic.actual_hydrogen_affine_graph
#print axioms ScottKinetic.actual_hydrogen_affine_eigen
