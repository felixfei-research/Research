import IwaniecActualTransverseIntegration

/-! Exact normalized p-energy convergence for the actual finite-dimensional
transverse witnesses. The normalization L^m is the true Lebesgue Jacobian,
and the leading energy factors into actual planar energy and positive
transverse cutoff mass. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualTransverseEnergy (m r : ℕ) (hr : r≤m) (ε p s L : ℝ)
    (hε : 0<ε) (hL : 0<L) : ℝ :=
  let X := actualEuclideanExteriorContinuous actualExteriorWedge (actualTransverseLowerU m r hr ε p L hε hL)
  let Y := actualEuclideanExteriorContinuous (fun a=>(actualExteriorWedge a).adjoint)
    (actualTransverseLowerV m r hr ε p L hε hL)
  ∫ x,‖X x+s • Y x‖^p

theorem actual_transverse_energy_exact (m r : ℕ) (hr : r≤m) (ε p s L : ℝ)
    (hε : 0<ε) (hL : 0<L) (hp : 0<p) :
    actualTransverseEnergy m r hr ε p s L hε hL=
      L^m*(∫ z,‖actualMixedMain m r hr ε p s hε z+L⁻¹ • actualMixedError m r hr ε p s hε z‖^p) := by
  let P := actualMixedMain m r hr ε p s hε
  let Q := actualMixedError m r hr ε p s hε
  let f (z : (Fin 2→ℝ)×(Fin m→ℝ)) := ‖P z+L⁻¹ • Q z‖^p
  obtain ⟨hP,hQ⟩ := actual_mixed_normalized_continuity m r hr ε p s hε
  have hf : Continuous f :=
    ((hP.add (continuous_const.smul hQ)).norm.rpow_const (fun _=>Or.inr hp.le))
  have hz (z : (Fin 2→ℝ)×(Fin m→ℝ)) (h : z∉actualMixedFixedK m) : f z=0 := by
    obtain ⟨hP,hQ⟩ := actual_mixed_normalized_zero m r hr ε p s hε z h
    simp [f,P,Q,hP,hQ,Real.zero_rpow hp.ne']
  unfold actualTransverseEnergy
  dsimp only
  simp_rw [actual_mixed_normalized_field m r hr ε p s L hε hL]
  change (∫ x : Fin (2+m)→ℝ,f (actualMixedHead m x,L⁻¹ • actualMixedTransverse m x))=_
  rw [actual_mixed_fin_integral m (fun z=>f (z.1,L⁻¹ • z.2)),actual_fixed_product_transverse_dilation m L hL f hf hz]

def actualTransverseNormalizedEnergy (m r : ℕ) (hr : r≤m) (ε p s t : ℝ) (hε : 0<ε) : ℝ :=
  actualTransverseEnergy m r hr ε p s (Real.exp t) hε (Real.exp_pos t)/(Real.exp t)^m

theorem actual_transverse_normalized_energy_limit (m r : ℕ) (hr : r≤m) (ε p s : ℝ)
    (hε : 0<ε) (hp : 0<p) :
    Tendsto (fun t : ℝ=>actualTransverseNormalizedEnergy m r hr ε p s t hε) atTop
      (𝓝 ((∫ x : ℝ×ℝ,actualPlanarRadius (actualPlanarX (actualLowerG ε p) (actualLowerDG ε p) x+
        s • actualPlanarY (actualLowerG ε p) (actualLowerDG ε p) x)^p)*actualTransverseCutoffMass m p)) := by
  obtain ⟨hP,hQ⟩ := actual_mixed_normalized_continuity m r hr ε p s hε
  have h := actual_compact_linear_perturbation_power_limit volume (actualMixedFixedK m)
    (actual_mixed_fixed_compact m) _ _ hP hQ
    (fun z hz=>(actual_mixed_normalized_zero m r hr ε p s hε z hz).1)
    (fun z hz=>(actual_mixed_normalized_zero m r hr ε p s hε z hz).2) p hp
  rw [actual_mixed_main_energy_factor m r hr ε p s hε] at h
  have h' := h.comp Real.tendsto_exp_atTop
  apply h'.congr'
  filter_upwards [] with t
  unfold actualTransverseNormalizedEnergy
  rw [actual_transverse_energy_exact m r hr ε p s _ hε (Real.exp_pos t) hp]
  change (∫ z,‖actualMixedMain m r hr ε p s hε z+(Real.exp t)⁻¹ • actualMixedError m r hr ε p s hε z‖^p)=_
  field_simp [show (Real.exp t)^m≠0 from pow_ne_zero _ (Real.exp_pos t).ne']

theorem actual_transverse_energy_plus_minus_limit (m r : ℕ) (hr : r≤m) (ε p : ℝ)
    (hε : 0<ε) (hp : 0<p) :
    Tendsto (fun t : ℝ=>actualTransverseNormalizedEnergy m r hr ε p 1 t hε) atTop
      (𝓝 (actualLowerEnergyPlus ε p*actualTransverseCutoffMass m p)) ∧
    Tendsto (fun t : ℝ=>actualTransverseNormalizedEnergy m r hr ε p (-1) t hε) atTop
      (𝓝 (actualLowerEnergyMinus ε p*actualTransverseCutoffMass m p)) := by
  constructor
  · simpa [actualLowerEnergyPlus] using actual_transverse_normalized_energy_limit m r hr ε p 1 hε hp
  · simpa [actualLowerEnergyMinus,sub_eq_add_neg] using actual_transverse_normalized_energy_limit m r hr ε p (-1) hε hp

theorem actual_transverse_primitives_support (m r : ℕ) (hr : r≤m) (ε p L : ℝ)
    (hε : 0<ε) (hL : 0<L) :
    let F := actualTransverseLowerU m r hr ε p L hε hL
    let G := actualTransverseLowerV m r hr ε p L hε hL
    ActualCubeSupport (max 2 (2*L)) F.value ∧ ActualCubeSupport (max 2 (2*L)) G.value ∧
      (∀ j,ActualCubeSupport (max 2 (2*L)) (F.jet j)) ∧
      (∀ j,ActualCubeSupport (max 2 (2*L)) (G.jet j)) := by
  dsimp only
  obtain ⟨hU,hV,hUj,hVj⟩ := actual_planar_scalar_support ε p hε
  have hη := actual_euclidean_cutoff_support (d:=Fin m) L hL
  have hηj := actual_euclidean_cutoff_jet_support (d:=Fin m) L hL
  have hF := actual_mixed_primitive_support m (actualPlanarScalarU ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis (actualTransverseDegreeSet m r hr)) 2 (2*L) hU hUj hη hηj
  have hG := actual_mixed_primitive_support m (actualPlanarScalarV ε p hε) (actualEuclideanCutoff L hL)
    (actualExteriorBasis (insert (Fin.castAdd m 0) (insert (Fin.castAdd m 1) (actualTransverseDegreeSet m r hr))))
    2 (2*L) hV hVj hη hηj
  exact ⟨hF.1,hG.1,hF.2,hG.2⟩

#print axioms IwaniecMartin.actual_transverse_energy_exact
#print axioms IwaniecMartin.actual_transverse_normalized_energy_limit
#print axioms IwaniecMartin.actual_transverse_energy_plus_minus_limit
#print axioms IwaniecMartin.actual_transverse_primitives_support
end IwaniecMartin
