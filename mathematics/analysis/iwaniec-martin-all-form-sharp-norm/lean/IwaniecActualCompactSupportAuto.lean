import IwaniecActualEuclideanCompactNorm

/-! Every actual C¹ compactly supported Euclidean primitive has a
common slightly larger support cube for its value and coordinate
derivatives. This discharges the explicit cube-support interface of
the Euclidean estimate for the usual compactly supported class. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem actual_compact_field_cube_support (F : C(d→ℝ,U)) (hK : HasCompactSupport F) :
    ∃ c≥0,ActualCubeSupport c F := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  let c := max 0 R + 1
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro x hx
  by_contra hn
  have hx' : x∈tsupport F := subset_closure hn
  obtain ⟨j,hj⟩ := hx
  have h := (norm_le_pi_norm x j).trans (hR x hx')
  rw [Real.norm_eq_abs] at h
  have hcR : R < c := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  linarith

theorem actual_euclidean_jet_cube_support (F : ActualEuclideanC1Test d U) (c : ℝ)
    (hV : ActualCubeSupport c F.value) (j : d) :
    ActualCubeSupport (c+1) (F.jet j) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx
  let e := Pi.single (M:=fun _ : d=>ℝ) j (1:ℝ)
  have hN : ∀ᶠ s : ℝ in 𝓝 0, c < |(x+s • e) k| := by
    have hC : Continuous (fun s : ℝ=>|(x+s • e) k|) := by fun_prop
    have hh := hC.tendsto (0:ℝ)
    apply hh.eventually
    apply Ioi_mem_nhds
    simpa only [zero_smul,add_zero] using (show c < |x k| by linarith only [hk])
  have hD := F.derivative x j
  have h0 : HasDerivAt (fun s : ℝ=>F.value (x+s • e)) (0:U) 0 := by
    apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:U))).congr_of_eventuallyEq
    filter_upwards [hN] with s hs
    exact hV _ ⟨k,hs.le⟩
  exact hD.unique h0

theorem actual_euclidean_compact_common_support (F G : ActualEuclideanC1Test d U)
    (hF : HasCompactSupport F.value) (hG : HasCompactSupport G.value) :
    ∃ c≥0,ActualCubeSupport c F.value ∧ ActualCubeSupport c G.value ∧
      (∀ j,ActualCubeSupport c (F.jet j)) ∧ (∀ j,ActualCubeSupport c (G.jet j)) := by
  obtain ⟨cF,hcF,hVF⟩ := actual_compact_field_cube_support F.value hF
  obtain ⟨cG,hcG,hVG⟩ := actual_compact_field_cube_support G.value hG
  let c := max cF cG+1
  have hF' : cF+1≤c := add_le_add_right (le_max_left _ _) _
  have hG' : cG+1≤c := add_le_add_right (le_max_right _ _) _
  have hMono (a : ℝ) (f : (d→ℝ)→U) (ha : a≤c) (h : ActualCubeSupport a f) :
      ActualCubeSupport c f := by
    intro x hx
    obtain ⟨j,hj⟩ := hx
    exact h x ⟨j,ha.trans hj⟩
  exact ⟨c,by dsimp [c]; positivity,hMono cF F.value (by linarith only [hF']) hVF,
    hMono cG G.value (by linarith only [hG']) hVG,
    fun j=>hMono (cF+1) (F.jet j) hF' (actual_euclidean_jet_cube_support F cF hVF j),
    fun j=>hMono (cG+1) (G.jet j) hG' (actual_euclidean_jet_cube_support G cG hVG j)⟩

theorem literal_euclidean_compact_supported_primitive_norm (n : ℕ)
    (F G : ActualEuclideanC1Test (Fin (n+1)) (ActualExteriorSpace (Fin (n+1))))
    (hF : HasCompactSupport F.value) (hG : HasCompactSupport G.value)
    (p : ℝ) (hp : 2<p) :
    let X := actualEuclideanExteriorContinuous actualExteriorWedge F
    let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  obtain ⟨c,hc,hV,hW,hJ,hK⟩ := actual_euclidean_compact_common_support F G hF hG
  exact literal_euclidean_compact_exterior_primitive_norm F G c p hc hp hV hW hJ hK

#print axioms IwaniecMartin.actual_compact_field_cube_support
#print axioms IwaniecMartin.actual_euclidean_jet_cube_support
#print axioms IwaniecMartin.actual_euclidean_compact_common_support
#print axioms IwaniecMartin.literal_euclidean_compact_supported_primitive_norm
end IwaniecMartin
