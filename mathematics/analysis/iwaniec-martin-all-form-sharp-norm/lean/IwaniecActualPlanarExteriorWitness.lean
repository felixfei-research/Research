import IwaniecActualPlanarExteriorEnergy

/-! Direct sharp lower witness in the true Euclidean exterior
coefficient model on two coordinates: every smaller constant fails
for actual compact C¹ scalar and two-form primitives. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_planar_exterior_lower_witness (p C : ℝ) (hp : 2<p) (hC : C<p-1) :
    ∃ F G : ActualEuclideanC1Test (Fin 2) (ActualExteriorSpace (Fin 2)),
      ActualCubeSupport 2 F.value ∧ ActualCubeSupport 2 G.value ∧
      (∀ j,ActualCubeSupport 2 (F.jet j)) ∧ (∀ j,ActualCubeSupport 2 (G.jet j)) ∧
      let X := actualEuclideanExteriorContinuous actualExteriorWedge F
      let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
      0<(∫ x,‖X x+Y x‖^p)^(1/p) ∧
      C*(∫ x,‖X x+Y x‖^p)^(1/p)<(∫ x,‖X x-Y x‖^p)^(1/p) := by
  obtain ⟨hPlus,hLim⟩ := actual_lower_planar_ratio_limit p hp
  have hGt := hLim.eventually (Ioi_mem_nhds hC)
  have he : ∀ᶠ t : ℝ in atTop,
      0≤t ∧ 0<actualLowerEnergyPlus (actualLowerEpsilon t) p ∧
      C<(actualLowerEnergyMinus (actualLowerEpsilon t) p/actualLowerEnergyPlus (actualLowerEpsilon t) p)^(1/p) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hPlus,hGt] with t ht hP hG
    exact ⟨ht,hP,hG⟩
  obtain ⟨t,ht,hP,hG⟩ := he.exists
  obtain ⟨hε,_,_⟩ := actual_lower_epsilon_log t ht
  let ε := actualLowerEpsilon t
  let F := actualPlanarLowerU ε p hε
  let G := actualPlanarLowerV ε p hε
  obtain ⟨hF,hG',hFj,hGj⟩ := actual_planar_lower_compact_support ε p hε
  refine ⟨F,G,hF,hG',hFj,hGj,?_⟩
  dsimp only
  have hEq := actual_planar_exterior_energy ε p hε
  dsimp only at hEq
  change 0<(∫ x,‖actualEuclideanExteriorContinuous actualExteriorWedge F x+
      actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G x‖^p)^(1/p) ∧
      C*(∫ x,‖actualEuclideanExteriorContinuous actualExteriorWedge F x+
      actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G x‖^p)^(1/p)<
      (∫ x,‖actualEuclideanExteriorContinuous actualExteriorWedge F x-
      actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G x‖^p)^(1/p)
  rw [hEq.1,hEq.2]
  have hP' : 0<(actualLowerEnergyPlus ε p)^(1/p) := Real.rpow_pos_of_pos hP _
  refine ⟨hP',?_⟩
  have hN : 0≤actualLowerEnergyMinus ε p :=
    integral_nonneg fun _=>Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hh : C<(actualLowerEnergyMinus ε p/actualLowerEnergyPlus ε p)^(1/p) := hG
  rw [Real.div_rpow hN hP.le] at hh
  exact (lt_div_iff₀ hP').mp hh

#print axioms IwaniecMartin.actual_planar_exterior_lower_witness
end IwaniecMartin
