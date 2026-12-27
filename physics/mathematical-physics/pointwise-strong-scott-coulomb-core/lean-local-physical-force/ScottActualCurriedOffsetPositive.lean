import ScottActualBochnerPointwise

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1500000

/-- Actual positive ionic offset form at each spin-resolved Bochner fibre,
for the original full-system Rayleigh lower bound and the true scaled
antisymmetric H² state. -/
theorem actual_curried_offset_nonneg (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(hZ:∀ j,0≤Z j)(t:Fin s)
    {a:ℝ}(ha:0<a)(p:Space 3)(E:ℝ)
    (hE:∀ q:(molecularHamiltonian (s:=s) (tagProductIndex e idx) R Z).domain,
      (q:L)∈fermionicSector (tagProductIndex e idx)→‖(q:L)‖=1→
      E≤(⟪(q:L),molecularHamiltonian (tagProductIndex e idx) R Z q⟫_ℂ).re)
    (u:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let g:=curriedIonicFieldMap e idx t (u:L)
    let h:=curriedIonicFieldMap e idx t (taggedSpectatorOffsetField e idx (scaledNuclei R a p) Z a (a^2*E) u)
    ∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪g x,h x⟫_ℂ).re:=by
  intro g h
  let C:=scaledFermionicOffset (s:=s) idx (scaledNuclei R a p) Z a (a^2*E)
  have hC:=actual_scaled_ionic_offset e idx R Z hZ t ha p E hE
  exact graph_pair_nonnegative_ae C hC.2 g h
    (curried_ionic_offset_graph_ae e idx (scaledNuclei R a p) Z a (a^2*E) t u hu)

end
end ScottKinetic
#print axioms ScottKinetic.actual_curried_offset_nonneg
