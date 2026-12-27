import ScottMolecularScalingGeometry

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace N s) (d:=d+3)
local notation "I" => (Fin N×Fin M)⊕(Fin N×Fin N)
set_option maxHeartbeats 1800000

def scaledMolecularHamiltonian (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):L→ₗ.[ℂ] L:=
  cartesianCoulombHamiltonian (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (fun t=>a*molecularTermCharge Z t)

theorem scaled_molecular_hamiltonian_selfadjoint (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):
    IsSelfAdjoint (scaledMolecularHamiltonian (s:=s) idx R Z a):=
  cartesian_coulomb_hamiltonian_selfadjoint _ _ _ _

def molecularPotentialMap (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ):
    (A).domain→ₗ[ℂ] L:=
  cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R) (molecular_term_measurable idx R)
    (fun t=>a*molecularTermCharge Z t)

theorem scaled_molecular_hamiltonian_apply (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)
    (u:(A).domain):scaledMolecularHamiltonian idx R Z a u=A u+molecularPotentialMap idx R Z a u:=rfl

theorem scaled_molecular_weight_exact (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(x:Space (d+3)):
    cartesianTotalWeight (molecularTermTag idx) (molecularTermCenter idx R) (fun t=>a*molecularTermCharge Z t) x=
      a*molecularPotential idx R Z x:=by
  rw [←molecular_total_weight_exact]
  unfold cartesianTotalWeight
  simp_rw [mul_assoc]
  rw [Finset.mul_sum]

theorem molecular_potential_map_ae (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a:ℝ)(u:(A).domain):
    molecularPotentialMap idx R Z a u=ᵐ[volume] (fun x=>(a*molecularPotential idx R Z x) • (u:L) x):=by
  have h:=cartesian_total_potential_ae (molecularTermTag idx) (molecularTermCenter idx R)
      (molecular_term_measurable idx R) (fun t=>a*molecularTermCharge Z t) u
  filter_upwards [h] with x hx
  change molecularPotentialMap idx R Z a u x=
    cartesianTotalWeight (molecularTermTag idx) (molecularTermCenter idx R) (fun t=>a*molecularTermCharge Z t) x • (u:L) x at hx
  rw [hx,scaled_molecular_weight_exact]

/-- The full molecular graph intertwines with the actual coordinate
unitary, at precisely the physical scaled nuclear geometry and
coefficient of every Coulomb interaction. -/
theorem actual_scaled_molecular_graph (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(u:(molecularHamiltonian (s:=s) idx R Z).domain):
    let U:=affineL2Unitary (H:=SpinSpace N s) ha (commonMolecularCenter idx p)
    (U (u:L),(a^2:ℂ) • U (molecularHamiltonian idx R Z u))∈
      (scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a).graph:=by
  intro U
  let b:=commonMolecularCenter idx p
  obtain ⟨v,hv⟩:=(A).mem_graph_iff.mp (actual_affine_free_graph (H:=SpinSpace N s) ha b u)
  change (v:L)=U (u:L) ∧ A v=(a^2:ℂ) • U (A u) at hv
  let P:=molecularPotentialMap (s:=s) idx R Z 1
  let Q:=molecularPotentialMap (s:=s) idx (scaledNuclei R a p) Z a
  have hP:P u=cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z) u:=by
      unfold P molecularPotentialMap
      simp only [one_mul]
  have hp:Q v=(a^2:ℂ) • U (P u):=by
    apply Lp.ext
    have h0:=molecular_potential_map_ae idx (scaledNuclei R a p) Z a v
    have h1:=molecular_potential_map_ae idx R Z 1 u
    have h2:=affine_unitary_ae ha b (u:L)
    have h3:=affine_unitary_ae ha b (P u)
    have h4:=Lp.coeFn_smul (a^2:ℂ) (U (P u))
    filter_upwards [h0,(affine_coordinate_quasi ha b).ae_eq_comp h1,h2,h3,h4] with x h0 h1 h2 h3 h4
    change Q v x=(a*molecularPotential idx (scaledNuclei R a p) Z x) • (v:L) x at h0
    change P u (affineCoordinate a b x)=(1*molecularPotential idx R Z (affineCoordinate a b x)) • (u:L) (affineCoordinate a b x) at h1
    rw [h0,h4,Pi.smul_apply,h3,h1,one_mul,hv.1,h2,molecular_potential_affine idx R Z ha p x]
    simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
    congr 1
    -- Only the scalar Coulomb scaling remains.
    push_cast
    field_simp [ha.ne']
    ac_rfl
  refine (scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a).mem_graph_iff.mpr ⟨v,hv.1,?_⟩
  change A v+Q v=(a^2:ℂ) • U (A u+cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z) u)
  rw [←hP,hv.2,hp,map_add,smul_add]

/-- True physical antisymmetric eigenvectors obey the exact jointly
scaled labeled molecular equation, with energy scaled by the square
of the physical length. -/
theorem actual_scaled_fermionic_eigenvector (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (u:(fermionicMolecularHamiltonian (s:=s) idx R Z).domain)
    (he:fermionicMolecularHamiltonian idx R Z u=(E:ℂ) • (u:fermionicSector (s:=s) idx)):
    let B:=scaledMolecularHamiltonian (s:=s) idx (scaledNuclei R a p) Z a
    ∃ v:B.domain,(v:L)=affineL2Unitary ha (commonMolecularCenter idx p) ((u:fermionicSector (s:=s) idx):L) ∧
      (v:L)∈fermionicSector idx ∧ B v=((a^2*E:ℂ)) • (v:L):=by
  intro B
  let w:(molecularHamiltonian (s:=s) idx R Z).domain:=⟨((u:fermionicSector (s:=s) idx):L),u.prop⟩
  have hw:molecularHamiltonian idx R Z w=(E:ℂ) • (w:L):=by
    exact congrArg Subtype.val he
  have hg:=actual_scaled_molecular_graph idx R Z ha p w
  obtain ⟨v,hv⟩:=B.mem_graph_iff.mp hg
  change (v:L)=affineL2Unitary ha (commonMolecularCenter idx p) (w:L) ∧
    B v=(a^2:ℂ) • affineL2Unitary ha (commonMolecularCenter idx p) (molecularHamiltonian idx R Z w) at hv
  refine ⟨v,hv.1,?_,?_⟩
  · rw [hv.1]
    exact molecular_affine_fermionic idx ha p _ (u:fermionicSector (s:=s) idx).prop
  · rw [hv.2,hw,map_smul,smul_smul,←hv.1]

end
end ScottKinetic
#print axioms ScottKinetic.scaled_molecular_hamiltonian_selfadjoint
#print axioms ScottKinetic.molecular_potential_map_ae
#print axioms ScottKinetic.actual_scaled_molecular_graph
#print axioms ScottKinetic.actual_scaled_fermionic_eigenvector
