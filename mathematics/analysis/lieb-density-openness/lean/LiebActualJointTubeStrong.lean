import LiebActualJointTubeCoefficients

/-! Actual retained/removed configuration wave and all Cartesian jets
converge jointly at positive limiting radius, not merely their
scalar factors or pointwise masses. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_fixed_CLM_L2_strong {Y H G : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure Y) (P : H→L[ℝ]G) (v : ℕ→Y→H) (v0 : Y→H)
    (hv : ∀ n,MemLp (v n) 2 μ) (hv0 : MemLp v0 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖v n x-v0 x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖P (v n x)-P (v0 x)‖^2 ∂μ) atTop (𝓝 0) :=
  actual_bounded_CLM_L2_strong μ (fun _ _=>P) (fun _=>P) v v0 ‖P‖ (norm_nonneg _)
    (fun _ _=>le_rfl) (fun _=>le_rfl) (fun _=>aestronglyMeasurable_const) aestronglyMeasurable_const
    hv hv0 hS (Eventually.of_forall fun _=>tendsto_const_nhds)

theorem actual_physical_spin_tube_joint_strong (F : ℕ→ActualPhysicalConfigApprox N d V)
    (F0 : ActualPhysicalConfigApprox N d V) (ell : ℕ→ℝ) (ell0 a : ℝ)
    (ha : 0<a) (hLo : ∀ n,a≤ell n) (hLo0 : a≤ell0) (hL : Tendsto ell atTop (𝓝 ell0))
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖actualPhysicalSpinRemoved (ell n) (F n).value x-actualPhysicalSpinRemoved ell0 F0.value x‖^2) atTop (𝓝 0) ∧
    (∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalSpinRemovedJet (ell n) (F n).value (F n).jet i x-
      actualPhysicalSpinRemovedJet ell0 F0.value F0.jet i x‖^2) atTop (𝓝 0)) ∧
    Tendsto (fun n=>∫ x,‖actualPhysicalSpinRetained (ell n) (F n).value x-actualPhysicalSpinRetained ell0 F0.value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalSpinRetainedJet (ell n) (F n).value (F n).jet i x-
      actualPhysicalSpinRetainedJet ell0 F0.value F0.jet i x‖^2) atTop (𝓝 0) := by
  let P : V→L[ℝ]V := actualSpinAllOneProjection
  let G n := (F n).mapCLM P
  let G0 := F0.mapCLM P
  have hG := actual_fixed_CLM_L2_strong volume P (fun n=>(F n).value) F0.value
    (fun n=>(F n).valueMem) F0.valueMem hF
  have hGj i := actual_fixed_CLM_L2_strong volume P (fun n=>(F n).jet i) (F0.jet i)
    (fun n=>(F n).jetMem i) (F0.jetMem i) (hJ i)
  let C n (x:X) := Real.cos (actualPhysicalTubeAngle (ell n) x)
  let C0 (x:X) := Real.cos (actualPhysicalTubeAngle ell0 x)
  let S n (x:X) := 1-Real.sin (actualPhysicalTubeAngle (ell n) x)
  let S0 (x:X) := 1-Real.sin (actualPhysicalTubeAngle ell0 x)
  have hθ e := (actual_physical_tube_angle_smooth (N:=N) (d:=d) e).continuous
  have hC n : Measurable (C n) := (Real.continuous_cos.comp (hθ (ell n))).measurable
  have hC0 : Measurable C0 := (Real.continuous_cos.comp (hθ ell0)).measurable
  have hS n : Measurable (S n) := (continuous_const.sub (Real.continuous_sin.comp (hθ (ell n)))).measurable
  have hS0 : Measurable S0 := (continuous_const.sub (Real.continuous_sin.comp (hθ ell0))).measurable
  have hc n x : |C n x|≤1 := Real.abs_cos_le_one _
  have hc0 x : |C0 x|≤1 := Real.abs_cos_le_one _
  have hs n x : |S n x|≤2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1)]; linarith only [Real.abs_sin_le_one (actualPhysicalTubeAngle (ell n) x)])
  have hs0 x : |S0 x|≤2 := (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1)]; linarith only [Real.abs_sin_le_one (actualPhysicalTubeAngle ell0 x)])
  have hL0 := actual_tube_positive_radius_coeff_data ell ell0 a ha hLo hLo0 hL ((0,0):I)
  have hCV := actual_varying_Hilbert_multiplier_strong volume C C0 (fun n=>(G n).value) G0.value 1 (by norm_num)
    hc hc0 hC hC0 hL0.1 (fun n=>(G n).valueMem) G0.valueMem hG
  have hSV := actual_varying_Hilbert_multiplier_strong volume S S0 (fun n=>(G n).value) G0.value 2 (by norm_num)
    hs hs0 hS hS0 hL0.2.1 (fun n=>(G n).valueMem) G0.valueMem hG
  refine ⟨hCV.2.2,?_,?_,?_⟩
  · intro i
    let DC n (x:X) := Real.sin (actualPhysicalTubeAngle (ell n) x)*actualTubeAngleJet (ell n) i x
    let DC0 (x:X) := Real.sin (actualPhysicalTubeAngle ell0 x)*actualTubeAngleJet ell0 i x
    have hData := actual_tube_positive_radius_coeff_data ell ell0 a ha hLo hLo0 hL i
    obtain ⟨B,hB,hBD,hBD0⟩ := hData.2.2.2.2
    have hDC n : Measurable (DC n) := ((Real.continuous_sin.comp (hθ (ell n))).mul (actual_tube_angle_jet_continuous (ell n) i)).measurable
    have hDC0 : Measurable DC0 := ((Real.continuous_sin.comp (hθ ell0)).mul (actual_tube_angle_jet_continuous ell0 i)).measurable
    have hCVJ := actual_varying_Hilbert_multiplier_strong volume C C0 (fun n=>(G n).jet i) (G0.jet i) 1 (by norm_num)
      hc hc0 hC hC0 hData.1 (fun n=>(G n).jetMem i) (G0.jetMem i) (hGj i)
    have hDCV := actual_varying_Hilbert_multiplier_strong volume DC DC0 (fun n=>(G n).value) G0.value B hB
      (fun n x=>(hBD n x).1) (fun x=>(hBD0 x).1) hDC hDC0 hData.2.2.1 (fun n=>(G n).valueMem) G0.valueMem hG
    exact actual_Hilbert_L2_sub_mem_strong volume _ _ _ _ hCVJ.1 hDCV.1 hCVJ.2.1 hDCV.2.1 hCVJ.2.2 hDCV.2.2
  · exact actual_Hilbert_L2_sub_mem_strong volume _ _ _ _ (fun n=>(F n).valueMem) hSV.1 F0.valueMem hSV.2.1 hF hSV.2.2
  · intro i
    let DS n (x:X) := Real.cos (actualPhysicalTubeAngle (ell n) x)*actualTubeAngleJet (ell n) i x
    let DS0 (x:X) := Real.cos (actualPhysicalTubeAngle ell0 x)*actualTubeAngleJet ell0 i x
    have hData := actual_tube_positive_radius_coeff_data ell ell0 a ha hLo hLo0 hL i
    obtain ⟨B,hB,hBD,hBD0⟩ := hData.2.2.2.2
    have hDS n : Measurable (DS n) := ((Real.continuous_cos.comp (hθ (ell n))).mul (actual_tube_angle_jet_continuous (ell n) i)).measurable
    have hDS0 : Measurable DS0 := ((Real.continuous_cos.comp (hθ ell0)).mul (actual_tube_angle_jet_continuous ell0 i)).measurable
    have hSVJ := actual_varying_Hilbert_multiplier_strong volume S S0 (fun n=>(G n).jet i) (G0.jet i) 2 (by norm_num)
      hs hs0 hS hS0 hData.2.1 (fun n=>(G n).jetMem i) (G0.jetMem i) (hGj i)
    have hDSV := actual_varying_Hilbert_multiplier_strong volume DS DS0 (fun n=>(G n).value) G0.value B hB
      (fun n x=>(hBD n x).2) (fun x=>(hBD0 x).2) hDS hDS0 hData.2.2.2.1 (fun n=>(G n).valueMem) G0.valueMem hG
    have hD := actual_Hilbert_L2_sub_mem_strong volume _ _ _ _ hSVJ.1 hDSV.1 hSVJ.2.1 hDSV.2.1 hSVJ.2.2 hDSV.2.2
    exact actual_Hilbert_L2_sub_mem_strong volume _ _ _ _ (fun n=>(F n).jetMem i)
      (fun n=>(hSVJ.1 n).sub (hDSV.1 n)) (F0.jetMem i) (hSVJ.2.1.sub hDSV.2.1) (hJ i) hD

#print axioms actual_fixed_CLM_L2_strong
#print axioms actual_physical_spin_tube_joint_strong
end LiebFiniteSpinSewing
