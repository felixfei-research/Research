import ScottFermionicCompactCore

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s M:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace N s) (d:=d+3)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
local notation "I" => (Fin N×Fin M)⊕(Fin N×Fin N)
set_option maxHeartbeats 2500000

theorem molecular_potential_graph_bound (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (u:(A).domain):
    ‖cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R)
      (molecular_term_measurable idx R) (molecularTermCharge Z) u‖≤
      (∑ t:I,|molecularTermCharge Z t|)*(‖A u‖+‖(u:L)‖):=by
  have h:=ScottFourier.finite_coulomb_relative_bound (volume:Measure (Space d)) A
    (fun t:I=>physicalCoordinateUnitary (H:=SpinSpace N s) (molecularTermTag idx t))
    (molecularTermCenter idx R) (molecular_term_measurable idx R)
    (fun t:I=>actual_cartesian_coulomb_coordinate_graph (molecularTermTag idx t))
    (molecularTermCharge Z) u (ε:=1) zero_lt_one
  change ‖cartesianTotalPotential (molecularTermTag idx) (molecularTermCenter idx R)
      (molecular_term_measurable idx R) (molecularTermCharge Z) u‖≤_ at h
  simpa only [mul_one,inv_one,mul_add] using h

theorem molecular_graph_continuity (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (u:(A).domain)(v:ℕ→(A).domain)
    (hU:Tendsto (fun n=>(v n:L)) atTop (𝓝 (u:L)))
    (hA:Tendsto (fun n=>A (v n)) atTop (𝓝 (A u))):
    Tendsto (fun n=>molecularHamiltonian idx R Z (v n)) atTop
      (𝓝 (molecularHamiltonian idx R Z u)):=by
  let V:=cartesianTotalPotential (H:=SpinSpace N s) (molecularTermTag idx) (molecularTermCenter idx R)
      (molecular_term_measurable idx R) (molecularTermCharge Z)
  let C:ℝ:=∑ t:I,|molecularTermCharge Z t|
  have hv:Tendsto (fun n=>V (v n)) atTop (𝓝 (V u)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hu:=tendsto_iff_norm_sub_tendsto_zero.mp hU
    have ha:=tendsto_iff_norm_sub_tendsto_zero.mp hA
    have hzero:Tendsto (fun n=>C*(‖A (v n)-A u‖+‖(v n:L)-(u:L)‖)) atTop (𝓝 0):=by
      simpa only [zero_add,mul_zero] using tendsto_const_nhds.mul (ha.add hu)
    apply squeeze_zero (fun _=>norm_nonneg _) _ hzero
    intro n
    rw [←map_sub V]
    have h:=molecular_potential_graph_bound idx R Z (v n-u)
    change ‖V (v n-u)‖≤C*(‖(A).toFun (v n-u)‖+‖((v n-u):L)‖) at h
    simpa only [map_sub,Submodule.coe_sub] using h
  change Tendsto (fun n=>A (v n)+V (v n)) atTop (𝓝 (A u+V u))
  exact hA.add hv

theorem fermionic_compact_energy_convergence (idx:Fin (d+3)≃Fin N×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)
    (u:(A).domain)(hu:(u:L)∈fermionicSector idx):
    let q:=fermionicCompactGraphSequence idx u hu
    let v:=fun n=>compactFreeDom (q.field n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
    Tendsto (fun n=> (⟪(v n:L),molecularHamiltonian idx R Z (v n)⟫_ℂ).re) atTop
      (𝓝 (⟪(u:L),molecularHamiltonian idx R Z u⟫_ℂ).re):=by
  intro q v
  have hU:Tendsto (fun n=>(v n:L)) atTop (𝓝 (u:L)):=q.strongU
  have hA:Tendsto (fun n=>A (v n)) atTop (𝓝 (A u)):=q.strongFree
  exact Complex.continuous_re.continuousAt.tendsto.comp (hU.inner (molecular_graph_continuity idx R Z u v hU hA))

end
end ScottKinetic
#print axioms ScottKinetic.molecular_potential_graph_bound
#print axioms ScottKinetic.molecular_graph_continuity
#print axioms ScottKinetic.fermionic_compact_energy_convergence
