import IwaniecActualAnnularCore
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]
local notation "L" => Lp W (ENNReal.ofReal p) (volume : Measure V)

theorem actual_annular_physical_Lp_limit (f:S) (hp:2≤p) :
    Tendsto (fun j=> (actualAnnularPhysical j f).toLp (ENNReal.ofReal p) volume)
      atTop (𝓝 (f.toLp (ENNReal.ofReal p) volume)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h:=actual_annular_physical_Lp_integral_error f p hp
  have h0:0<p := by linarith
  have h1:(0:ℝ)<1/p := one_div_pos.mpr h0
  have hc:= (Real.continuousAt_rpow_const 0 (1/p) (Or.inr h1.le)).tendsto.comp h
  rw [Real.zero_rpow h1.ne'] at hc
  apply hc.congr'
  filter_upwards [] with j
  let F:=SchwartzMap.toLpCLM ℂ W (ENNReal.ofReal p) (volume : Measure V)
  change _=‖F (actualAnnularPhysical j f)-F f‖
  rw [←map_sub]
  change _=‖((actualAnnularPhysical j f-f).memLp _ _).toLp _‖
  rw [actual_Lp_norm_eq_power_root volume p h0]
  rfl

def actualAnnularPhysicalInput : actualAnnularSpectralCore (n:=n)→ₗ[ℂ] L :=
  (SchwartzMap.toLpCLM ℂ W (ENNReal.ofReal p) (volume : Measure V)).toLinearMap.comp
    ((SchwartzMap.fourierTransformCLE ℂ).symm.toLinearEquiv.toLinearMap.comp
      actualAnnularSpectralCore.subtype)

theorem actual_annular_physical_input_injective :
    Function.Injective (actualAnnularPhysicalInput (n:=n) p) := by
  intro f g h
  apply Subtype.ext
  apply (SchwartzMap.fourierTransformCLE ℂ).symm.injective
  exact SchwartzMap.injective_toLp (ENNReal.ofReal p) volume h

theorem actual_annular_physical_input_dense (hp:2≤p) :
    DenseRange (actualAnnularPhysicalInput (n:=n) p) := by
  have hS : DenseRange (fun f:S=>f.toLp (ENNReal.ofReal p) (volume : Measure V)) :=
    actual_schwartz_dense_Lp _ (by simp)
  intro x
  apply (isClosed_closure.closure_subset_iff.mpr ?_) (hS x)
  rintro y ⟨f,rfl⟩
  apply mem_closure_of_tendsto (actual_annular_physical_Lp_limit p f hp)
  apply Eventually.of_forall
  intro j
  let g:actualAnnularSpectralCore (n:=n):=⟨actualAnnularSchwartz j (SchwartzMap.fourierTransformCLE ℂ f),
    actual_annular_cutoff_in_core j (SchwartzMap.fourierTransformCLE ℂ f)⟩
  exact ⟨g,rfl⟩

#print axioms IwaniecMartin.actual_annular_physical_Lp_limit
#print axioms IwaniecMartin.actualAnnularPhysicalInput
#print axioms IwaniecMartin.actual_annular_physical_input_injective
#print axioms IwaniecMartin.actual_annular_physical_input_dense
end IwaniecMartin
