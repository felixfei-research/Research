import IwaniecActualJointSchwartzLimit
import IwaniecActualHodgeSchwartzAgreement
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal RealInnerProductSpace
namespace IwaniecMartin
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
variable {ι:Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι
local notation "S" => 𝓢(V,E)

theorem actual_fourier_L1_difference_bound (f g:V→E) (hf:Integrable f) (hg:Integrable g) (ξ:V) :
    ‖𝓕 f ξ-𝓕 g ξ‖≤∫ x,‖f x-g x‖ := by
  have h : 𝓕 (f-g) ξ=𝓕 f ξ-𝓕 g ξ := by
    change (∫ x:V,𝐞 (-⟪x,ξ⟫) • (f-g) x) =
      (∫ x:V,𝐞 (-⟪x,ξ⟫) • f x)-(∫ x:V,𝐞 (-⟪x,ξ⟫) • g x)
    simp_rw [Pi.sub_apply,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf) ((Real.fourierIntegral_convergent_iff ξ).mpr hg)
  rw [←h]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ V) (f-g) ξ

theorem actual_L1_norm_sub_integral (f g:V→E) (hf:MemLp f 1 volume) (hg:MemLp g 1 volume) :
    ‖hf.toLp f-hg.toLp g‖=∫ x,‖f x-g x‖ := by
  rw [←MemLp.toLp_sub hf hg,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(hf.sub hg).coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem actual_L2_fourier_L1_intersection (f:V→E) (hf:Integrable f) (h2:MemLp f 2 volume) :
    actualL2Fourier (h2.toLp f)=ᵐ[volume] 𝓕 f := by
  letI : MeasurableSpace E:=borel E
  letI : BorelSpace E:=⟨rfl⟩
  let h1 := memLp_one_iff_integrable.mpr hf
  obtain ⟨g,_,hg1,hg2⟩:=actual_joint_Schwartz_limit f 1 2 (by simp) (by simp) h1 h2
  have hG := (actualL2Fourier (V:=V) (ι:=ι)).continuous.continuousAt.tendsto.comp hg2
  change Tendsto (fun j=>actualL2Fourier ((g j).toLp 2 volume)) atTop _ at hG
  simp_rw [actual_L2Fourier_schwartz] at hG
  have hMeas:=tendstoInMeasure_of_tendsto_Lp hG
  have hMeas' : TendstoInMeasure volume (fun j x=>𝓕 ((g j: S):V→E) x) atTop
      (actualL2Fourier (h2.toLp f)) := by
    apply hMeas.congr _ Filter.EventuallyEq.rfl
    intro j
    exact ((SchwartzMap.fourierTransformCLM ℂ (g j)).coeFn_toLp 2 volume).trans
      (Filter.EventuallyEq.of_eq (SchwartzMap.fourierTransformCLM_apply ℂ (g j)))
  obtain ⟨ns,hns,hae⟩:=hMeas'.exists_seq_tendsto_ae
  have hnorm:=tendsto_iff_norm_sub_tendsto_zero.mp hg1
  have hpw (ξ:V):Tendsto (fun j=>𝓕 ((g j: S):V→E) ξ) atTop (𝓝 (𝓕 f ξ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm (fun _=>norm_nonneg _)
    intro j
    change ‖𝓕 ((g j:S):V→E) ξ-𝓕 f ξ‖≤‖(g j).toLp 1 volume-h1.toLp f‖
    change _≤‖((g j).memLp 1 volume).toLp _-h1.toLp f‖
    rw [actual_L1_norm_sub_integral]
    exact actual_fourier_L1_difference_bound _ _ (g j).integrable hf ξ
  filter_upwards [hae] with ξ hξ
  exact tendsto_nhds_unique hξ ((hpw ξ).comp hns.tendsto_atTop)

#print axioms IwaniecMartin.actual_fourier_L1_difference_bound
#print axioms IwaniecMartin.actual_L1_norm_sub_integral
#print axioms IwaniecMartin.actual_L2_fourier_L1_intersection
end IwaniecMartin
