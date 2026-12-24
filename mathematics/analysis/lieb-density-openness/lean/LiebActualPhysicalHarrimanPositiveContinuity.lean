import LiebActualCanonicalHarrimanRoot

/-! Transfer the actual AC positive-mass strong Slater theorem
through the genuine Cartesian measure equivalence, including every
physical changed-column derivative. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "Z" => (Fin d→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_real_L2_mass_strong {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : ℕ→S→ℝ) (g : S→ℝ) (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hS : Tendsto (fun n=>∫ x,(f n x-g x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(f n x)^2 ∂μ) atTop (𝓝 (∫ x,(g x)^2 ∂μ)) := by
  have h := actual_toLp_strong_from_squared_integral μ f g hf hg
    (by simpa only [Real.norm_eq_abs,sq_abs] using hS)
  have he (u : S→ℝ) (hu : MemLp u 2 μ) : (∫ x,(u x)^2 ∂μ)=‖hu.toLp u‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]
    simp [pow_two]
  simp_rw [he _ (hf _)]
  rw [he _ hg]
  exact h.norm.pow 2

theorem actual_physical_Harriman_complex_memLp (H : ActualHarrimanPhysicalInput d) :
    MemLp (actualCartesianNormalizedHarriman H.a H.m N H.f) 2 ∧
      ∀ i : I,MemLp (actualCartesianNormalizedHarrimanJet H.a H.m N H.f H.df i) 2 := by
  let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f
  let du j k := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k j
  have hU (k : Fin (N+1)) := actual_physical_harriman_orbital_measurable_memLp (N:=N) H k
  have h := actual_configuration_slater_memLp u du (fun k=>(hU k).1)
    (fun j k=>((hU k).2.2 j).1) (fun k=>(hU k).2.1) (fun j k=>((hU k).2.2 j).2)
  exact ⟨h.1.const_mul _,fun i=>(h.2 i).const_mul _⟩

theorem actual_real_part_L2_strong {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : ℕ→S→ℂ) (g : S→ℂ) (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hS : Tendsto (fun n=>∫ x,‖f n x-g x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,((f n x).re-(g x).re)^2 ∂μ) atTop (𝓝 0) := by
  have hB (n x) : ((f n x).re-(g x).re)^2≤‖f n x-g x‖^2 := by
    rw [←Complex.sub_re,←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
  have hI n := (memLp_two_iff_integrable_sq_norm ((hf n).sub hg).aestronglyMeasurable).mp ((hf n).sub hg)
  have hR n : Integrable (fun x=>((f n x).re-(g x).re)^2) μ := by
    apply (hI n).mono'
    · have h := Complex.continuous_re.comp_aestronglyMeasurable ((hf n).sub hg).aestronglyMeasurable
      simpa only [Pi.sub_apply,Complex.sub_re] using h.pow 2
    · filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hB n x
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _)
    (fun n=>integral_mono (hR n) (hI n) (hB n)) hS

theorem actual_physical_Harriman_positive_strong
    (H : ℕ→ActualHarrimanPhysicalInput d) (H0 : ActualHarrimanPhysicalInput d)
    (ha : Tendsto (fun n=>∫ t,((H n).a t-H0.a t)^2) atTop (𝓝 0))
    (hda : Tendsto (fun n=>∫ t,((H n).da t-H0.da t)^2) atTop (𝓝 0))
    (hf : Tendsto (fun n=>∫ x,((H n).f x-H0.f x)^2) atTop (𝓝 0))
    (hdf : ∀ j,Tendsto (fun n=>∫ x,((H n).df j x-H0.df j x)^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(((H n).config N).value x-(H0.config N).value x)^2) atTop (𝓝 0) ∧
      ∀ i : I,Tendsto (fun n=>∫ x,(((H n).config N).jet i x-(H0.config N).jet i x)^2) atTop (𝓝 0) := by
  let e := actualCartesianHeadTail d
  let E' := actualCartesianConfigHeadTail N d
  let μ := (volume : Measure ℝ).prod (volume : Measure Z)
  have hp := (actual_cartesian_head_tail_measure d).symm e
  have hP := actual_cartesian_config_head_tail_measure N d
  have he (p : ℝ×Z) : e.symm p=(0:Fin (d+1)).insertNth p.1 p.2 := by
    unfold e actualCartesianHeadTail
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  let f n := (H n).f ∘ e.symm
  let f0 := H0.f ∘ e.symm
  let df n j := (H n).df j ∘ e.symm
  let df0 j := H0.df j ∘ e.symm
  have hFm n : Measurable (f n) := (H n).fMeasure.comp e.symm.measurable
  have hf0m : Measurable f0 := H0.fMeasure.comp e.symm.measurable
  have hF n : MemLp (f n) 2 μ := (H n).fMem.comp_measurePreserving hp
  have hF0 : MemLp f0 2 μ := H0.fMem.comp_measurePreserving hp
  have hDm n j : Measurable (df n j) := ((H n).dfMeasure j).comp e.symm.measurable
  have hd0m j : Measurable (df0 j) := (H0.dfMeasure j).comp e.symm.measurable
  have hD n j : MemLp (df n j) 2 μ := ((H n).dfMem j).comp_measurePreserving hp
  have hD0 j : MemLp (df0 j) 2 μ := (H0.dfMem j).comp_measurePreserving hp
  have hSf : Tendsto (fun n=>∫ x,(f n x-f0 x)^2 ∂μ) atTop (𝓝 0) := by
    apply hf.congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.symm.measurableEmbedding (fun x=>((H n).f x-H0.f x)^2)).symm
  have hSd j : Tendsto (fun n=>∫ x,(df n j x-df0 j x)^2 ∂μ) atTop (𝓝 0) := by
    apply (hdf j).congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.symm.measurableEmbedding (fun x=>((H n).df j x-H0.df j x)^2)).symm
  have hStrong (j : Fin (d+1)) := actual_normalized_harriman_AC_positive_mass_strong μ N
    (fun n=>(H n).a) (fun n=>(H n).da) H0.a H0.da
    (fun n=>(H n).aMem) H0.aMem (fun n=>(H n).daMem) H0.daMem
    (fun n=>(H n).aAC) H0.aAC ha hda
    (fun n=>(H n).m) H0.m (fun n=>(H n).posMass) H0.posMass (fun n=>(H n).aMass) H0.aMass
    f (fun n=>df n j) f0 (df0 j) hFm hf0m (fun n=>hDm n j) (hd0m j)
    (fun n=>(memLp_two_iff_integrable_sq (hF n).aestronglyMeasurable).mp (hF n))
    ((memLp_two_iff_integrable_sq hF0.aestronglyMeasurable).mp hF0)
    (fun n=>(memLp_two_iff_integrable_sq (hD n j).aestronglyMeasurable).mp (hD n j))
    ((memLp_two_iff_integrable_sq (hD0 j).aestronglyMeasurable).mp (hD0 j)) hSf (hSd j)
    (if j=0 then 1 else 0)
  let V n := actualCartesianNormalizedHarriman (H n).a (H n).m N (H n).f
  let V0 := actualCartesianNormalizedHarriman H0.a H0.m N H0.f
  let W n i := actualCartesianNormalizedHarrimanJet (H n).a (H n).m N (H n).f (H n).df i
  let W0 i := actualCartesianNormalizedHarrimanJet H0.a H0.m N H0.f H0.df i
  have hV : Tendsto (fun n=>∫ x,‖V n x-V0 x‖^2) atTop (𝓝 0) := by
    apply (hStrong 0).1.congr'
    filter_upwards [] with n
    have h := hP.integral_comp E'.measurableEmbedding
      (fun x=>‖normalizedHarrimanSlater (H n).a (H n).m N (f n) x-
        normalizedHarrimanSlater H0.a H0.m N f0 x‖^2)
    rw [←h]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [V,V0,actual_cartesian_normalized_Harriman_matches,f,f0,Function.comp_def,he,actual_cartesian_config_head_tail_apply]
  have hW (i : I) : Tendsto (fun n=>∫ x,‖W n i x-W0 i x‖^2) atTop (𝓝 0) := by
    apply ((hStrong i.2).2 i.1).congr'
    filter_upwards [] with n
    have h := hP.integral_comp E'.measurableEmbedding
      (fun x=>‖normalizedHarrimanColumnDerivative (H n).a (H n).m N (f n) (df n i.2) (if i.2=0 then 1 else 0) i.1 x-
        normalizedHarrimanColumnDerivative H0.a H0.m N f0 (df0 i.2) (if i.2=0 then 1 else 0) i.1 x‖^2)
    rw [←h]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [W,W0,actual_cartesian_normalized_Harriman_jet_matches,f,f0,df,df0,Function.comp_def,he,
      actual_cartesian_config_head_tail_apply]
  exact ⟨actual_real_part_L2_strong volume V V0 (fun n=>(actual_physical_Harriman_complex_memLp (N:=N) (H n)).1)
      (actual_physical_Harriman_complex_memLp (N:=N) H0).1 hV,
    fun i=>actual_real_part_L2_strong volume (fun n=>W n i) (W0 i)
      (fun n=>(actual_physical_Harriman_complex_memLp (N:=N) (H n)).2 i)
      ((actual_physical_Harriman_complex_memLp (N:=N) H0).2 i) (hW i)⟩

#print axioms actual_real_L2_mass_strong
#print axioms actual_physical_Harriman_complex_memLp
#print axioms actual_real_part_L2_strong
#print axioms actual_physical_Harriman_positive_strong
end LiebFiniteSpinSewing
