import IwaniecActualTransverseDegree

/-! The original all-dimensional sharp lower bound in actual compact
Euclidean exterior coefficient primitives, for every nontrivial
homogeneous degree. Both transverse error terms are removed through
the proved true power-integral scaling and limit. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

theorem actual_transverse_lower_ratio_limit (m r : ℕ) (hr : r≤m) (ε p : ℝ)
    (hε : 0<ε) (hp : 2<p) (hPlus : 0<actualLowerEnergyPlus ε p) :
    (∀ᶠ t : ℝ in atTop,0<actualTransverseEnergy m r hr ε p 1 (Real.exp t) hε (Real.exp_pos t)) ∧
    Tendsto (fun t : ℝ=>(actualTransverseEnergy m r hr ε p (-1) (Real.exp t) hε (Real.exp_pos t)/
      actualTransverseEnergy m r hr ε p 1 (Real.exp t) hε (Real.exp_pos t))^(1/p)) atTop
      (𝓝 ((actualLowerEnergyMinus ε p/actualLowerEnergyPlus ε p)^(1/p))) := by
  let M := actualTransverseCutoffMass m p
  have hM : 0<M := actual_transverse_cutoff_mass_pos m p (by linarith)
  have hN : 0<actualLowerEnergyPlus ε p*M := mul_pos hPlus hM
  obtain ⟨hP,hQ⟩ := actual_transverse_energy_plus_minus_limit m r hr ε p hε (by linarith)
  have hpos := hP.eventually (Ioi_mem_nhds hN)
  have hpos' : ∀ᶠ t : ℝ in atTop,0<actualTransverseEnergy m r hr ε p 1 (Real.exp t) hε (Real.exp_pos t) := by
    filter_upwards [hpos] with t ht
    change 0<actualTransverseEnergy m r hr ε p 1 (Real.exp t) hε (Real.exp_pos t)/(Real.exp t)^m at ht
    exact (div_pos_iff.mp ht).resolve_right (fun hh=>(not_lt_of_ge (pow_pos (Real.exp_pos t) m).le) hh.2) |>.1
  refine ⟨hpos',?_⟩
  have hquot := hQ.div hP hN.ne'
  have he : (actualLowerEnergyMinus ε p*M)/(actualLowerEnergyPlus ε p*M)=
      actualLowerEnergyMinus ε p/actualLowerEnergyPlus ε p := by
    field_simp [hM.ne',hPlus.ne']
  have hquot' : Tendsto (fun t : ℝ=>actualTransverseNormalizedEnergy m r hr ε p (-1) t hε/
      actualTransverseNormalizedEnergy m r hr ε p 1 t hε) atTop
      (𝓝 (actualLowerEnergyMinus ε p/actualLowerEnergyPlus ε p)) := he ▸ hquot
  have hQlim : Tendsto (fun t : ℝ=>actualTransverseEnergy m r hr ε p (-1) (Real.exp t) hε (Real.exp_pos t)/
      actualTransverseEnergy m r hr ε p 1 (Real.exp t) hε (Real.exp_pos t)) atTop
      (𝓝 (actualLowerEnergyMinus ε p/actualLowerEnergyPlus ε p)) := by
    apply hquot'.congr'
    filter_upwards [hpos'] with t ht
    unfold actualTransverseNormalizedEnergy
    field_simp [ht.ne',show (Real.exp t)^m≠0 from pow_ne_zero _ (Real.exp_pos t).ne']
  exact ((Real.continuous_rpow_const (show 0≤1/p by positivity)).tendsto _).comp hQlim

theorem actual_all_degree_exterior_lower_witness (m r : ℕ) (hr : r≤m) (p C : ℝ)
    (hp : 2<p) (hC : C<p-1) :
    ∃ F G : ActualEuclideanC1Test (Fin (2+m)) (ActualExteriorSpace (Fin (2+m))),∃ c≥0,
      ActualCubeSupport c F.value ∧ ActualCubeSupport c G.value ∧
      (∀ j,ActualCubeSupport c (F.jet j)) ∧ (∀ j,ActualCubeSupport c (G.jet j)) ∧
      (∀ x,ActualExteriorDegree r (F.value x)) ∧
      (∀ x,ActualExteriorDegree (r+2) (G.value x)) ∧
      let X := actualEuclideanExteriorContinuous actualExteriorWedge F
      let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
      (∀ x,ActualExteriorDegree (r+1) (X x)) ∧
      (∀ x,ActualExteriorDegree (r+1) (Y x)) ∧
      0<(∫ x,‖X x+Y x‖^p)^(1/p) ∧
      C*(∫ x,‖X x+Y x‖^p)^(1/p)<(∫ x,‖X x-Y x‖^p)^(1/p) := by
  obtain ⟨hPlus,hPlanar⟩ := actual_lower_planar_ratio_limit p hp
  have he : ∀ᶠ t : ℝ in atTop,0≤t ∧ 0<actualLowerEnergyPlus (actualLowerEpsilon t) p ∧
      C<(actualLowerEnergyMinus (actualLowerEpsilon t) p/actualLowerEnergyPlus (actualLowerEpsilon t) p)^(1/p) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hPlus,hPlanar.eventually (Ioi_mem_nhds hC)] with t ht hP hQ
    exact ⟨ht,hP,hQ⟩
  obtain ⟨t,ht,hP,hQ⟩ := he.exists
  let ε := actualLowerEpsilon t
  have hε : 0<ε := (actual_lower_epsilon_log t ht).1
  obtain ⟨hPlus',hMixed⟩ := actual_transverse_lower_ratio_limit m r hr ε p hε hp hP
  have he' : ∀ᶠ u : ℝ in atTop,
      0<actualTransverseEnergy m r hr ε p 1 (Real.exp u) hε (Real.exp_pos u) ∧
      C<(actualTransverseEnergy m r hr ε p (-1) (Real.exp u) hε (Real.exp_pos u)/
        actualTransverseEnergy m r hr ε p 1 (Real.exp u) hε (Real.exp_pos u))^(1/p) := by
    filter_upwards [hPlus',hMixed.eventually (Ioi_mem_nhds hQ)] with u hu hv
    exact ⟨hu,hv⟩
  obtain ⟨u,hu,hv⟩ := he'.exists
  let L := Real.exp u
  have hL : 0<L := Real.exp_pos u
  let F := actualTransverseLowerU m r hr ε p L hε hL
  let G := actualTransverseLowerV m r hr ε p L hε hL
  obtain ⟨hF,hG,hFj,hGj⟩ := actual_transverse_primitives_support m r hr ε p L hε hL
  obtain ⟨hFd,hGd,hXd,hYd⟩ := actual_transverse_primitive_and_field_degree m r hr ε p L hε hL
  refine ⟨F,G,max 2 (2*L),by positivity,hF,hG,hFj,hGj,hFd,hGd,hXd,hYd,?_⟩
  let Eplus := actualTransverseEnergy m r hr ε p 1 L hε hL
  let Eminus := actualTransverseEnergy m r hr ε p (-1) L hε hL
  have hp' : 0<Eplus := hu
  have hm' : 0≤Eminus := integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hpRoot : 0<Eplus^(1/p) := Real.rpow_pos_of_pos hp' _
  have hR : C<(Eminus/Eplus)^(1/p) := hv
  rw [Real.div_rpow hm' hp'.le] at hR
  have hStrict := (lt_div_iff₀ hpRoot).mp hR
  simpa [Eplus,Eminus,actualTransverseEnergy,F,G,sub_eq_add_neg] using And.intro hpRoot hStrict

#print axioms IwaniecMartin.actual_transverse_lower_ratio_limit
#print axioms IwaniecMartin.actual_all_degree_exterior_lower_witness
end IwaniecMartin
