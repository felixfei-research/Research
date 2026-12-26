import ScottActualCoulombCoordinateGraph
import ScottFreeCoulombHamiltonian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
set_option maxHeartbeats 1500000

def cartesianCoulombWeight (e:Fin (d+3)≃Fin d⊕Fin 3)(c:Space d→Space 3)(x:Space (d+3)):ℝ:=
  1/‖(physicalCoordinateSplit e x).2-c (physicalCoordinateSplit e x).1‖

theorem cartesian_weight_exact (e:Fin (d+3)≃Fin d⊕Fin 3)(c:Space d→Space 3)(x:Space (d+3)):
    ScottFourier.actualHardyWeight 0 c (physicalCoordinateSplit e x)=cartesianCoulombWeight e c x:=by
  unfold ScottFourier.actualHardyWeight ScottFourier.coulombR cartesianCoulombWeight
  simp [Real.sqrt_sq (norm_nonneg _)]

def cartesianCoulombTerm (e:Fin (d+3)≃Fin d⊕Fin 3)(c:Space d→Space 3)(hc:Measurable c):
    (A).domain→ₗ[ℂ] L:=
  ScottFourier.actualCoulombTerm (volume:Measure (Space d)) A (physicalCoordinateUnitary e) c hc
    (actual_cartesian_coulomb_coordinate_graph e)

/-- The automatically constructed Coulomb term acts by the literal
 reciprocal physical distance in the original Euclidean coordinates. -/
theorem cartesian_coulomb_term_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(c:Space d→Space 3)(hc:Measurable c)(u:(A).domain):
    cartesianCoulombTerm e c hc u=ᵐ[volume]
      (fun x=>cartesianCoulombWeight e c x • (u:L) x):=by
  let J:=physicalCoordinateUnitary (H:=H) e
  let t:=cartesianCoulombTerm e c hc u
  have ht:J t=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun z=>ScottFourier.actualHardyWeight 0 c z • J (u:L) z):=by
    change J (ScottFourier.actualCoulombTerm _ A J c hc (actual_cartesian_coulomb_coordinate_graph e) u)=ᵐ[_] _
    unfold ScottFourier.actualCoulombTerm ScottFourier.coulombWeightMap
    simp only [LinearMap.coe_mk,AddHom.coe_mk]
    rw [J.apply_symm_apply]
    exact MemLp.coeFn_toLp _
  have h0:=physical_coordinate_unitary_ae e t
  have h1:=physical_coordinate_unitary_ae e (u:L)
  let S:=physicalCoordinateSplit e
  have hm:=(physical_coordinate_split_measure e).quasiMeasurePreserving
  filter_upwards [hm.ae_eq_comp ht,hm.ae_eq_comp h0,hm.ae_eq_comp h1] with x hx htx hux
  change J t (S x)=ScottFourier.actualHardyWeight 0 c (S x) • J (u:L) (S x) at hx
  change J t (S x)=t (S.symm (S x)) at htx
  change J (u:L) (S x)=(u:L) (S.symm (S x)) at hux
  rw [S.symm_apply_apply] at htx hux
  rw [htx,hux] at hx
  change t x=cartesianCoulombWeight e c x • (u:L) x
  exact hx.trans (by rw [cartesian_weight_exact])

variable {ι:Type*} [Fintype ι]

/-- The actual finite signed Cartesian Coulomb Hamiltonian, with no
 supplied component coordinate graph or physical H² domain assumption.
 Nuclear centers are constant functions; electron-pair centers may be
 measurable functions of the spectator coordinates. -/
def cartesianCoulombHamiltonian (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ):L→ₗ.[ℂ] L:=
  actualFreeCoulombHamiltonian (volume:Measure (Space d)) (fun j=>physicalCoordinateUnitary (e j)) c hc
    (fun j=>actual_cartesian_coulomb_coordinate_graph (e j)) z

theorem cartesian_coulomb_hamiltonian_selfadjoint (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ):IsSelfAdjoint (cartesianCoulombHamiltonian (H:=H) e c hc z):=
  actual_free_coulomb_selfadjoint _ _ _ _ _ _

theorem cartesian_coulomb_hamiltonian_domain (e:ι→Fin (d+3)≃Fin d⊕Fin 3)(c:ι→Space d→Space 3)
    (hc:∀ j,Measurable (c j))(z:ι→ℝ)(u:L):
    u∈(cartesianCoulombHamiltonian e c hc z).domain ↔
      MemLp (fun k=>kineticWeight k • actualFourierUnitary u k) 2 volume:=Iff.rfl

theorem cartesian_coulomb_term_bound (e:Fin (d+3)≃Fin d⊕Fin 3)(c:Space d→Space 3)(hc:Measurable c)
    (u:(A).domain){ε:ℝ}(hε:0<ε):‖cartesianCoulombTerm e c hc u‖≤ε*‖A u‖+ε⁻¹*‖(u:L)‖:=
  ScottFourier.actual_coulomb_term_infinitesimal _ _ _ _ _ _ _ hε

end
end ScottKinetic
#print axioms ScottKinetic.cartesian_coulomb_term_ae
#print axioms ScottKinetic.cartesian_coulomb_hamiltonian_selfadjoint
#print axioms ScottKinetic.cartesian_coulomb_hamiltonian_domain
#print axioms ScottKinetic.cartesian_coulomb_term_bound
