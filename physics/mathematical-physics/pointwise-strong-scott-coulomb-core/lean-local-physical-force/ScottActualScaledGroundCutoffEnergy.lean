import ScottActualCutoffKineticIonicCross
import ScottActualScaledGroundForceData

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1800000

/-- Actual local H² tag Laplacian estimate for a jointly scaled
physical fermionic ground eigenstate. Both actual ionic and singular
Coulomb repulsion cross terms are nonnegative; all local graph and
force approximations are derived, not supplied independently. -/
theorem actual_scaled_ground_cutoff_energy (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)(t:Fin s)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(scaledMolecularHamiltonian (s:=s) (tagProductIndex e idx) (scaledNuclei R a p) Z a).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx))
    (he:scaledMolecularHamiltonian (tagProductIndex e idx) (scaledNuclei R a p) Z a u=
      ((a^2*E:ℝ):ℂ) • (u:L))
    (b₁ b₂:Space 3→ℝ)(hb₂Inf:ContDiff ℝ ∞s b₂){D₁ D₂ C L₁ L₂:ℝ}
    (hb₁:ScottFourier.TagCutoff b₁ D₁)(hb₂:ScottFourier.TagCutoff b₂ D₂)
    (hC:0≤C)(hL₁:0≤L₁)(hL₂:0≤L₂)
    (hn:ScottFourier.NestedDerivativeCutoffs b₁ b₂)
    (hL₁B:∀ x,|ScottFourier.tagLaplacian b₁ x|≤L₁)
    (hL₂B:∀ x,|ScottFourier.tagLaplacian b₂ x|≤L₂)
    (hLs:∀ x,x∉ball (0:Space 3) 4→ScottFourier.tagLaplacian b₂ x=0)
    (hCoulomb:(∑ j,a*Z j)≤C ∨ ∀ x∈ball (0:Space 3) 4,
      |ScottFourier.tagNuclearPotential (fun j=>a*Z j) (scaledNuclei R a p) x|≤C):
    let U:=curriedIonicFieldMap e idx t (u:L)
    letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
    ∃ (Tb:Space 3→fermionicSector (s:=s) idx)(seq:ℕ→Space 3→fermionicSector (s:=s) idx),
      ScottFourier.TagGraphApprox (fun x=>b₂ x • U x) Tb seq ∧
      (∫ x:Space 3,‖b₂ x • U x‖^2)≤ScottFourier.tagLocalMass U ∧
      (∫ x:Space 3,‖Tb x‖^2)≤ScottFourier.tagUniformForceCoeff C D₁ D₂ L₂*ScottFourier.tagLocalMass U:=by
  intro U
  letI:InnerProductSpace ℝ (fermionicSector (s:=s) idx):=InnerProductSpace.complexToReal
  let J:=curriedIonicFieldMap e idx t
  let O:=J (taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) u)
  let W:=J (actualTagRepulsionMap e idx a u)
  let z:=fun j=>a*Z j
  let c:=scaledNuclei R a p
  let V:=ScottFourier.tagNuclearPotential z c
  have hz:∀ j,0≤z j:=fun j=>mul_nonneg ha.le (hZ j)
  have hg:=actual_scaled_ground_uncut_force_data e idx R Z hZ t ha p E hE u hu he
  obtain ⟨v,seq,P,Ta,Tb,hv,hP,hGa,hGb,hEq,hMass,hF,hForce⟩:=
    actual_force_graph_local_cutoff U O W z c hz hg b₁ b₂ hb₁ hb₂ hC hL₁ hL₂ hn hL₁B hL₂B hLs hCoulomb
  let C':=scaledFermionicOffset (s:=s) idx c Z a (a^2*E)
  have hC':IsSelfAdjoint C' ∧ (∀ w:C'.domain,0≤(⟪(w:fermionicSector (s:=s) idx),C' w⟫_ℂ).re):=
    actual_scaled_ionic_offset e idx R Z hZ t ha p E hE
  have hgo:=curried_ionic_offset_graph_ae e idx c Z a (a^2*E) t u hu
  have hbM:AEStronglyMeasurable b₂ (volume:Measure (Space 3)):=hb₂.smooth.continuous.aestronglyMeasurable
  have hbB:∀ᵐ x ∂volume,|b₂ x|≤1:=ae_of_all _ hb₂.valueBound
  have hO:=ScottFourier.bounded_real_weight_memLp b₂ hbM zero_le_one hbB O (Lp.memLp O)
  have hW:=ScottFourier.bounded_real_weight_memLp b₂ hbM zero_le_one hbB W (Lp.memLp W)
  have hApos:=actual_cutoff_kinetic_ionic_cross C' hC'.1 hC'.2 _ Tb _ _ hGb hO
    (actual_cutoff_spectator_graph C' U O b₂ hgo)
  have hWpos:=actual_physical_cutoff_repulsive_cross e idx a ha.le t u hu b₂ hb₂Inf hb₂ hL₂ hL₂B
    Tb (fun n x=>b₂ x • seq n x) hGb
  have heN:=ScottFourier.actual_tagged_l2_force_bound Tb _ _ _ hGb.hT hO hW hF hEq hApos hWpos
  exact ⟨Tb,(fun n x=>b₂ x • seq n x),hGb,hMass,heN.trans hForce⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_scaled_ground_cutoff_energy
