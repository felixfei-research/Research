import ScottElectronCartesianTags

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "I" => (Fin N×Fin M)⊕(Fin N×Fin N)
local notation "G" => Equiv.Perm (Fin N)
set_option maxHeartbeats 1800000

def molecularTermTag (idx:Fin (d+3)≃Fin N×Fin 3)(t:I):Fin (d+3)≃Fin d⊕Fin 3:=
  electronTagSplit idx (Sum.elim Prod.fst Prod.fst t)

def molecularTermCenter (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(t:I):Space d→Space 3:=
  Sum.elim (fun t _=>R t.2) (fun t=>electronPairCenter idx t.1 t.2) t

theorem molecular_term_measurable (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(t:I):
    Measurable (molecularTermCenter idx R t):=by
  cases t with
  | inl t=>exact measurable_const
  | inr t=>exact electron_pair_center_measurable idx t.1 t.2

def molecularTermCharge (Z:Fin M→ℝ)(t:I):ℝ:=
  Sum.elim (fun t=> -Z t.2) (fun t=>if t.1=t.2 then 0 else (1:ℝ)/2) t

def molecularPotential (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(x:Space (d+3)):ℝ:=
  (∑ i:Fin N,∑ a:Fin M, -Z a*(1/‖electronPosition idx x i-R a‖))+
    ∑ i:Fin N,∑ j:Fin N, (if i=j then 0 else (1:ℝ)/2)*(1/‖electronPosition idx x i-electronPosition idx x j‖)

theorem molecular_total_weight_exact (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(x:Space (d+3)):
    cartesianTotalWeight (molecularTermTag idx) (molecularTermCenter idx R) (molecularTermCharge Z) x=
      molecularPotential idx R Z x:=by
  classical
  unfold cartesianTotalWeight molecularPotential
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    simp [molecularTermTag,molecularTermCenter,molecularTermCharge,cartesianCoulombWeight,electron_tag_position]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:i=j
    · simp [molecularTermCharge,h]
    · simp [molecularTermTag,molecularTermCenter,molecularTermCharge,cartesianCoulombWeight,electron_tag_position,
        electron_pair_center_exact idx h x,h]

theorem molecular_potential_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (σ:G)(x:Space (d+3)):
    molecularPotential idx R Z (electronCoordinateExchange idx σ x)=molecularPotential idx R Z x:=by
  unfold molecularPotential
  simp only [electron_position_exchange]
  congr 1
  · exact Fintype.sum_equiv σ _ _ (fun _=>rfl)
  · have he (i:Fin N):
        (∑ j:Fin N,(if i=j then 0 else (1:ℝ)/2)*(1/‖electronPosition idx x (σ i)-electronPosition idx x (σ j)‖))=
        (∑ j:Fin N,(if σ i=j then 0 else (1:ℝ)/2)*(1/‖electronPosition idx x (σ i)-electronPosition idx x j‖)):=by
      apply Fintype.sum_equiv σ
      intro j
      simp [σ.injective.eq_iff]
    simp_rw [he]
    exact Fintype.sum_equiv σ _ _ (fun _=>rfl)

def molecularHamiltonian (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ):L→ₗ.[ℂ] L:=
  cartesianCoulombHamiltonian (molecularTermTag idx) (molecularTermCenter idx R)
    (molecular_term_measurable idx R) (molecularTermCharge Z)

theorem molecular_hamiltonian_selfadjoint (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ):
    IsSelfAdjoint (molecularHamiltonian (s:=s) idx R Z):=
  cartesian_coulomb_hamiltonian_selfadjoint _ _ _ _

theorem molecular_hamiltonian_domain_invariant (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (σ:G)(u:(molecularHamiltonian (s:=s) idx R Z).domain):
    electronExchange idx σ (u:L)∈(molecularHamiltonian (s:=s) idx R Z).domain:=
  physical_symmetry_domain _ _ u

theorem molecular_hamiltonian_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (σ:G)(u:(molecularHamiltonian (s:=s) idx R Z).domain):
    molecularHamiltonian idx R Z ⟨electronExchange idx σ (u:L),molecular_hamiltonian_domain_invariant idx R Z σ u⟩=
      electronExchange idx σ (molecularHamiltonian idx R Z u):=by
  apply cartesian_hamiltonian_symmetry
  apply ae_of_all
  intro x
  rw [molecular_total_weight_exact,molecular_total_weight_exact,molecular_potential_exchange]

instance fermionicSectorComplete (idx:Fin (d+3)≃Fin N×Fin 3): CompleteSpace (fermionicSector (s:=s) idx):=
  characterSectorComplete (electronExchange idx) electronSign

def fermionicMolecularHamiltonian (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ):
    fermionicSector (s:=s) idx→ₗ.[ℂ] fermionicSector (s:=s) idx:=
  characterRestrictedHamiltonian (electronExchange idx) electronSign (molecularHamiltonian idx R Z)
    (molecular_hamiltonian_domain_invariant idx R Z) (molecular_hamiltonian_exchange idx R Z)

theorem fermionic_molecular_hamiltonian_selfadjoint (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ):
    IsSelfAdjoint (fermionicMolecularHamiltonian (s:=s) idx R Z):=
  character_restricted_selfadjoint _ _ _ _ _ (electron_exchange_mul idx)
    electron_sign_mul electron_sign_square electron_sign_real (molecular_hamiltonian_selfadjoint idx R Z)

end
end ScottKinetic
#print axioms ScottKinetic.molecular_total_weight_exact
#print axioms ScottKinetic.molecular_potential_exchange
#print axioms ScottKinetic.molecular_hamiltonian_exchange
#print axioms ScottKinetic.fermionic_molecular_hamiltonian_selfadjoint
