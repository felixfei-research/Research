import ScottPhysicalSymmetryKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*} [Fintype ι]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
set_option maxHeartbeats 1800000

def cartesianTotalWeight (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (z:ι→ℝ)(x:Space (d+3)):ℝ:=
  ∑ j,z j*cartesianCoulombWeight (e j) (c j) x

def cartesianTotalPotential (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ):(A).domain→ₗ[ℂ] L:=
  ∑ j,(z j:ℂ) • cartesianCoulombTerm (e j) (c j) (hc j)

theorem cartesian_hamiltonian_map (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ)(u:(A).domain):
    cartesianCoulombHamiltonian e c hc z u=A u+cartesianTotalPotential e c hc z u:=rfl

theorem cartesian_total_potential_ae (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ)(u:(A).domain):
    cartesianTotalPotential e c hc z u=ᵐ[volume]
      (fun x=>cartesianTotalWeight e c z x • (u:L) x):=by
  classical
  unfold cartesianTotalPotential cartesianTotalWeight
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  have h (s:Finset ι): ((∑ j∈s,(z j:ℂ) • cartesianCoulombTerm (e j) (c j) (hc j) u):L)
      =ᵐ[volume] (fun x=>(∑ j∈s,z j*cartesianCoulombWeight (e j) (c j) x) • (u:L) x):=by
    induction s using Finset.induction_on with
    | empty =>
      simpa using Lp.coeFn_zero H 2 (volume:Measure (Space (d+3)))
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add ((z j:ℂ) • cartesianCoulombTerm (e j) (c j) (hc j) u)
          (∑ i∈s,(z i:ℂ) • cartesianCoulombTerm (e i) (c i) (hc i) u),
        Lp.coeFn_smul (z j:ℂ) (cartesianCoulombTerm (e j) (c j) (hc j) u),
        cartesian_coulomb_term_ae (e j) (c j) (hc j) u,ih] with x h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,Finset.sum_insert hj,add_smul]
      congr 1
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
      change ((z j:ℂ)*(cartesianCoulombWeight (e j) (c j) x:ℂ)) • (u:L) x = ((z j*cartesianCoulombWeight (e j) (c j) x:ℝ):ℂ) • (u:L) x
      rw [Complex.ofReal_mul]
  exact h Finset.univ

theorem cartesian_potential_symmetry (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ)
    (R:Space (d+3)≃ₗᵢ[ℝ] Space (d+3))(S:H≃ₗᵢ[ℂ] H)
    (hW:∀ᵐ x ∂volume,cartesianTotalWeight e c z (R x)=cartesianTotalWeight e c z x)
    (u:(A).domain):
    cartesianTotalPotential e c hc z (⟨physicalSymmetryUnitary R S (u:L),physical_symmetry_domain R S u⟩:(A).domain) =
      physicalSymmetryUnitary R S (cartesianTotalPotential e c hc z u):=by
  let U:=physicalSymmetryUnitary R S
  let v:(A).domain:=⟨U (u:L),physical_symmetry_domain R S u⟩
  apply Lp.ext
  filter_upwards [cartesian_total_potential_ae e c hc z v,
    R.measurePreserving.quasiMeasurePreserving.ae_eq_comp (cartesian_total_potential_ae e c hc z u),
    physical_symmetry_ae R S (u:L),
    physical_symmetry_ae R S (cartesianTotalPotential e c hc z u),hW] with x h1 h2 h3 h4 h5
  change cartesianTotalPotential e c hc z v x=U (cartesianTotalPotential e c hc z u) x
  rw [h1,h4]
  change cartesianTotalPotential e c hc z u (R x)=cartesianTotalWeight e c z (R x) • (u:L) (R x) at h2
  rw [h2,h5]
  change cartesianTotalWeight e c z x • U (u:L) x = _
  rw [h3]
  exact (S.toLinearEquiv.toLinearMap.map_smul_of_tower _ _).symm

theorem cartesian_hamiltonian_symmetry (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ)
    (R:Space (d+3)≃ₗᵢ[ℝ] Space (d+3))(S:H≃ₗᵢ[ℂ] H)
    (hW:∀ᵐ x ∂volume,cartesianTotalWeight e c z (R x)=cartesianTotalWeight e c z x)
    (u:(A).domain):
    cartesianCoulombHamiltonian e c hc z
        (⟨physicalSymmetryUnitary R S (u:L),physical_symmetry_domain R S u⟩:(A).domain) =
      physicalSymmetryUnitary R S (cartesianCoulombHamiltonian e c hc z u):=by
  let v:(A).domain:=⟨physicalSymmetryUnitary R S (u:L),physical_symmetry_domain R S u⟩
  change A v+cartesianTotalPotential e c hc z v=physicalSymmetryUnitary R S (A u+cartesianTotalPotential e c hc z u)
  rw [map_add,physical_symmetry_free_commute,cartesian_potential_symmetry e c hc z R S hW]

end
end ScottKinetic
#print axioms ScottKinetic.cartesian_total_potential_ae
#print axioms ScottKinetic.cartesian_potential_symmetry
#print axioms ScottKinetic.cartesian_hamiltonian_symmetry
