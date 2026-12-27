import ScottSpectatorProductFields

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
local notation "B₀" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=k+3)
local notation "B₁" => actualFreeKinetic (H:=SpinSpace n s) (d:=k+3)
set_option maxHeartbeats 2300000

/-- For almost every actual tag coordinate, each tag-spin component of
the full physical H² fermionic field belongs to the true shifted ionic
fermionic operator domain, and its image under this operator is exactly
the component of the four-term equation's spectator offset L² field.
All spin, graph, Coulomb and fibre identifications are derived from the
full molecular domain and antisymmetry. No pointwise graph assumption. -/
theorem actual_shifted_ionic_fiber (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)
    (u:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
    let U:=J (u:L)
    let O:=J (taggedSpectatorOffsetField e idx R Z a E u)
    let C:=scaledFermionicOffset (s:=s) idx R Z a E
    ∀ᵐ x ∂(volume:Measure (Space 3)),∀ t:Fin s,
      ∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ∃ hO:MemLp (fun y=>spinTagSelect t (O (y,x))) 2 volume,
      ∃ w:C.domain,((w:fermionicSector (s:=s) idx):F)=hU.toLp _ ∧
        ((C w:fermionicSector (s:=s) idx):F)=hO.toLp _:=by
  intro J U O C
  let T:=J (componentOnFull (spectatorIndices e) u)
  let V:=J (actualSpectatorPotentialMap e idx R Z a u)
  have hFields:=spectator_product_fields_ae e idx R Z a E u
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space (k+3)→Space (k+3)×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hFields':∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space (k+3))),
      V (y,x)=(a*molecularPotential idx R Z y) • U (y,x) ∧
      O (y,x)=T (y,x)+V (y,x)-(E:ℂ) • U (y,x):=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hFields)
  filter_upwards [actual_spectator_free_fiber e u,actual_spin_resolved_spectator_fiber e idx (u:L) hu,
      actual_product_memLp_slice O,hFields'] with x hFree hAnti hOL hField
  obtain ⟨hUL,hTL,hg⟩:=hFree
  intro t
  let S:=spinTagSelect (n:=n) t
  obtain ⟨hU,hUa⟩:=hAnti t
  have hO:MemLp (fun y=>S (O (y,x))) 2 volume:=S.comp_memLp' hOL
  have hT:MemLp (fun y=>S (T (y,x))) 2 volume:=S.comp_memLp' hTL
  obtain ⟨q,hq⟩:=(B₀).mem_graph_iff.mp hg
  change (q:G)=hUL.toLp _ ∧ B₀ q=hTL.toLp _ at hq
  have he:=coefficient_free_graph S q
  change (S.compLpL 2 volume (q:G),S.compLpL 2 volume (B₀ q))∈(B₁).graph at he
  rw [hq.1,hq.2,coefficient_comp_toLp,coefficient_comp_toLp] at he
  obtain ⟨v,hv⟩:=(B₁).mem_graph_iff.mp he
  change (v:F)=hU.toLp _ ∧ B₁ v=hT.toLp _ at hv
  have hva:(v:F)∈fermionicSector idx:=by rw [hv.1];exact hUa
  let w:C.domain:=⟨⟨(v:F),hva⟩,v.prop⟩
  refine ⟨hU,hO,w,hv.1,?_⟩
  have hEq:((C w:fermionicSector (s:=s) idx):F)=
      scaledMolecularHamiltonian idx R Z a v-(E:ℂ) • (v:F):=by
    change (1:ℂ) • (scaledMolecularHamiltonian idx R Z a v-(E:ℂ) • (v:F))=_
    simp
  rw [hEq,scaled_molecular_hamiltonian_apply]
  let W:=molecularPotentialMap (s:=s) idx R Z a v
  have hV:=molecular_potential_map_ae idx R Z a v
  have hw:((v:F):Space (k+3)→SpinSpace n s)=ᵐ[volume] (fun y=>S (U (y,x))):=by
    rw [hv.1]
    exact hU.coeFn_toLp
  have hWT:(B₁ v:Space (k+3)→SpinSpace n s)=ᵐ[volume] (fun y=>S (T (y,x))):=by
    rw [hv.2]
    exact hT.coeFn_toLp
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (B₁ v+W) ((E:ℂ) • (v:F)),Lp.coeFn_add (B₁ v) W,
    Lp.coeFn_smul (E:ℂ) (v:F),hV,hw,hWT,hO.coeFn_toLp,hField] with y h1 h2 h3 h4 h5 h6 h7 h8
  change (B₁ v+W-(E:ℂ) • (v:F)) y=hO.toLp _ y
  rw [h1,Pi.sub_apply,h2,Pi.add_apply,h3,Pi.smul_apply,h4,h5,h6,h7,h8.2,h8.1,map_sub,map_add]
  have hs1:S ((a*molecularPotential idx R Z y) • U (y,x))=(a*molecularPotential idx R Z y) • S (U (y,x)):=
    S.toLinearMap.map_smul_of_tower _ _
  have hs2:S ((E:ℂ) • U (y,x))=(E:ℂ) • S (U (y,x)):=S.map_smul _ _
  rw [hs1,hs2]


end
end ScottKinetic
#print axioms ScottKinetic.actual_shifted_ionic_fiber
