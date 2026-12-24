import LiebActualMultiCoordinateMarginalAC

/-! Global true multi-retained-coordinate square-root marginal and
jet. Associativity of the product measure preserves the original
wavefunction mass; Fubini and the true fibre Cauchy--Schwarz bound
give global L² measurability and kinetic control of its coordinate jet. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
variable [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
variable (μ : Measure Z) (ν : Measure Y) [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]

theorem actual_multi_Marginal_memLp_mass_kinetic
    (f d : Z×(ℝ×Y)→V)
    (hf : MemLp f 2 (μ.prod ((volume : Measure ℝ).prod ν)))
    (hd : MemLp d 2 (μ.prod ((volume : Measure ℝ).prod ν))) :
    let a (p : Z×ℝ) := actualMultiRootDensity ν f p.1 p.2
    let b (p : Z×ℝ) := actualMultiRootDensityJet ν f d p.1 p.2
    MemLp a 2 (μ.prod (volume : Measure ℝ)) ∧ MemLp b 2 (μ.prod (volume : Measure ℝ)) ∧
      (∫ p,(a p)^2 ∂μ.prod (volume : Measure ℝ))=∫ p,‖f p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν) ∧
      (∫ p,(b p)^2 ∂μ.prod (volume : Measure ℝ))≤∫ p,‖d p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν) := by
  let m := μ.prod (volume : Measure ℝ)
  let f' (p : (Z×ℝ)×Y) := f (p.1.1,(p.1.2,p.2))
  let d' (p : (Z×ℝ)×Y) := d (p.1.1,(p.1.2,p.2))
  let a (p : Z×ℝ) := actualMultiRootDensity ν f p.1 p.2
  let b (p : Z×ℝ) := actualMultiRootDensityJet ν f d p.1 p.2
  have hFP : MemLp f' 2 (m.prod ν) := hf.comp_measurePreserving (measurePreserving_prodAssoc μ volume ν)
  have hDP : MemLp d' 2 (m.prod ν) := hd.comp_measurePreserving (measurePreserving_prodAssoc μ volume ν)
  have hFI := (memLp_two_iff_integrable_sq_norm hFP.aestronglyMeasurable).mp hFP
  have hDI := (memLp_two_iff_integrable_sq_norm hDP.aestronglyMeasurable).mp hDP
  have hAM : AEStronglyMeasurable a m := by
    have hM := hFI.integral_prod_left.aestronglyMeasurable
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hM
  have hBM : AEStronglyMeasurable b m := by
    have hNum := (hFP.aestronglyMeasurable.inner (𝕜:=ℝ) hDP.aestronglyMeasurable).integral_prod_right'
    exact ((hAM.aemeasurable.inv).aestronglyMeasurable).mul hNum
  have hAeq (p : Z×ℝ) : (a p)^2=∫ y,‖f' (p,y)‖^2 ∂ν := by
    unfold a actualMultiRootDensity f'
    exact Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)
  have hAI : Integrable (fun p=>(a p)^2) m := hFI.integral_prod_left.congr (ae_of_all _ (fun p=>(hAeq p).symm))
  have hBound : ∀ᵐ p ∂m,(b p)^2≤∫ y,‖d' (p,y)‖^2 ∂ν := by
    filter_upwards [actual_Hilbert_fibre_L2_ae m ν f' hFP,actual_Hilbert_fibre_L2_ae m ν d' hDP] with p hft hdt
    have hRate : b p=inner ℝ (actualHilbertDirection (actualHilbertFibreL2 ν f' p)) (actualHilbertFibreL2 ν d' p) := by
      have hInner : inner ℝ (actualHilbertFibreL2 ν f' p) (actualHilbertFibreL2 ν d' p)=
          ∫ y,inner ℝ (f' (p,y)) (d' (p,y)) ∂ν := by
        simp only [actualHilbertFibreL2,dif_pos hft,dif_pos hdt,L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hft.coeFn_toLp,hdt.coeFn_toLp] with y hy hz
        rw [hy,hz]
      change (Real.sqrt (∫ y,‖f' (p,y)‖^2 ∂ν))⁻¹ * (∫ y,inner ℝ (f' (p,y)) (d' (p,y)) ∂ν)=_
      rw [←actual_Hilbert_fibre_L2_norm ν f' p hft,Real.sqrt_sq (norm_nonneg _),←hInner,actualHilbertDirection,real_inner_smul_left]
    rw [hRate,←actual_Hilbert_fibre_L2_norm ν d' p hdt]
    have h := (abs_real_inner_le_norm (actualHilbertDirection (actualHilbertFibreL2 ν f' p)) (actualHilbertFibreL2 ν d' p)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (actual_Hilbert_direction_bound _))
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  have hBI : Integrable (fun p=>(b p)^2) m := hDI.integral_prod_left.mono' (hBM.pow 2) (by
    filter_upwards [hBound] with p hp
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp)
  have hMass : (∫ p,(a p)^2 ∂m)=∫ p,‖f p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν) := by
    simp_rw [hAeq]
    rw [←integral_prod _ hFI]
    exact (measurePreserving_prodAssoc μ volume ν).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding (fun p=>‖f p‖^2)
  have hKin : (∫ p,(b p)^2 ∂m)≤∫ p,‖d p‖^2 ∂μ.prod ((volume : Measure ℝ).prod ν) := by
    apply (integral_mono_ae hBI hDI.integral_prod_left hBound).trans_eq
    rw [←integral_prod _ hDI]
    exact (measurePreserving_prodAssoc μ volume ν).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding (fun p=>‖d p‖^2)
  exact ⟨(memLp_two_iff_integrable_sq hAM).mpr hAI,(memLp_two_iff_integrable_sq hBM).mpr hBI,hMass,hKin⟩

#print axioms actual_multi_Marginal_memLp_mass_kinetic
end LiebFiniteSpinSewing

