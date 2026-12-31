import BaurActualAngularPlane
import Mathlib.Analysis.Fourier.AddCircle
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral AddCircle
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1200000

def baurCircleMeasure : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
def baurCircleCoeff (f:ℝ→ℂ) (m:ℤ) : ℂ :=
  (1/(2*Real.pi):ℝ) • ∫ θ,actualAngularPhase (-m) θ*f θ ∂baurCircleMeasure

theorem baur_circle_fourier_char (m:ℤ) (θ:ℝ):
    fourier (-m) (θ:AddCircle (2*Real.pi))=actualAngularPhase m θ := by
  rw [fourier_coe_apply]
  unfold actualAngularPhase
  congr 1
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem baur_circle_parseval (f:ℝ→ℂ) (hf:Continuous f):
    (Summable (fun m:ℤ=>‖baurCircleCoeff f m‖^2)) ∧
    (∑' m:ℤ,‖baurCircleCoeff f m‖^2)= (1/(2*Real.pi))*(∫ θ,‖f θ‖^2 ∂baurCircleMeasure) := by
  let L:=2*Real.pi
  have hL : 0<L := by dsimp [L];positivity
  letI : Fact (0<L):=⟨hL⟩
  let g := AddCircle.liftIoc L (-Real.pi) f
  have hg : Measurable g := by
    change Measurable (fun p:AddCircle L=>f ((AddCircle.measurableEquivIoc L (-Real.pi) p):ℝ))
    exact hf.measurable.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L (-Real.pi)).measurable)
  have hEnd : -Real.pi+L=Real.pi := by dsimp [L];ring
  have ha : (fun θ:ℝ=>g (θ:AddCircle L))=ᵐ[baurCircleMeasure] f := by
    unfold baurCircleMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact AddCircle.liftIoc_coe_apply (by simpa only [hEnd] using hθ)
  have mp : MeasurePreserving (fun θ:ℝ=>(θ:AddCircle L)) baurCircleMeasure volume := by
    simpa only [baurCircleMeasure,hEnd] using AddCircle.measurePreserving_mk L (-Real.pi)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)).bddAbove_image hf.norm.continuousOn
  letI : IsFiniteMeasure baurCircleMeasure := by unfold baurCircleMeasure;infer_instance
  have hLp : MemLp f 2 baurCircleMeasure := by
    apply MemLp.of_bound hf.aestronglyMeasurable C
    unfold baurCircleMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hC (mem_image_of_mem _ (Ioc_subset_Icc_self hθ))
  have hgv : MemLp g 2 (volume:Measure (AddCircle L)) := by
    have H : MemLp (fun θ:ℝ=>g (θ:AddCircle L)) 2 baurCircleMeasure := hLp.ae_eq ha.symm
    have hc := (memLp_map_measure_iff (f:=fun θ:ℝ=>(θ:AddCircle L)) (g:=g) (μ:=baurCircleMeasure)
      hg.aestronglyMeasurable mp.measurable.aemeasurable).2 H
    rwa [mp.map_eq] at hc
  have hvol : (volume:Measure (AddCircle L))=ENNReal.ofReal L • haarAddCircle := volume_eq_smul_haarAddCircle
  have hh : (haarAddCircle:Measure (AddCircle L))=(ENNReal.ofReal L)⁻¹ • volume := by
    rw [hvol,smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top,one_smul]
  have hgH : MemLp g 2 (haarAddCircle:Measure (AddCircle L)) := by
    rw [hh]
    exact hgv.smul_measure (by simp only [ENNReal.inv_ne_top];exact ENNReal.ofReal_ne_zero_iff.mpr hL)
  let G := hgH.toLp g
  have E (m:ℤ) : fourierCoeff g (-m)=baurCircleCoeff f m := by
    rw [fourierCoeff_eq_intervalIntegral g (-m) (-Real.pi),hEnd,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    unfold baurCircleCoeff baurCircleMeasure
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ha] with θ hθ
    rw [hθ]
    change fourier (-(-m)) (θ:AddCircle (2*Real.pi)) • f θ= _
    rw [baur_circle_fourier_char (-m),smul_eq_mul]
  have EG (m:ℤ) : fourierCoeff G (-m)=baurCircleCoeff f m := by
    calc
      fourierCoeff G (-m)=fourierCoeff g (-m) := by
        unfold fourierCoeff
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hgH.coeFn_toLp] with p hp
        change G p=g p at hp
        rw [hp]
      _=_ := E m
  have hS : Summable (fun j:ℤ=>‖fourierCoeff G j‖^2) := by
    have H := (fourierBasis.repr G).property.summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,fourierBasis_repr] using H
  have hNeg : (fun j:ℤ=>‖baurCircleCoeff f j‖^2)=(fun j:ℤ=>‖fourierCoeff G j‖^2) ∘ Equiv.neg ℤ := by
    funext j
    simp only [Function.comp_apply,Equiv.neg_apply,EG]
  constructor
  · rw [hNeg]
    exact (Equiv.neg ℤ).summable_iff.mpr hS
  · rw [hNeg]
    change (∑' j:ℤ,‖fourierCoeff G ((Equiv.neg ℤ) j)‖^2)=_
    have ht := (Equiv.neg ℤ).tsum_eq (fun j:ℤ=>‖fourierCoeff G j‖^2)
    rw [ht,tsum_sq_fourierCoeff]
    have hA : (∫ p:AddCircle L,‖G p‖^2 ∂haarAddCircle)=∫ p:AddCircle L,‖g p‖^2 ∂haarAddCircle :=
      MeasureTheory.integral_congr_ae ((hgH.coeFn_toLp).mono fun p hp=>by change G p=g p at hp; simp only [hp])
    rw [hA,hh,MeasureTheory.integral_smul_measure]
    have hB : (∫ p:AddCircle L,‖g p‖^2 ∂volume) = ∫ θ,‖f θ‖^2 ∂baurCircleMeasure := by
      rw [←mp.map_eq,integral_map mp.measurable.aemeasurable (show AEStronglyMeasurable (fun p:AddCircle L=>‖g p‖^2) (Measure.map (fun θ:ℝ=>(θ:AddCircle L)) baurCircleMeasure) from (hg.norm.pow_const 2).aestronglyMeasurable)]
      exact MeasureTheory.integral_congr_ae (ha.mono fun θ hθ=>by simp only [Function.comp_apply,hθ])
    rw [hB,ENNReal.toReal_inv,ENNReal.toReal_ofReal hL.le,smul_eq_mul]
    simp [L,one_div]

#print axioms baur_circle_fourier_char
#print axioms baur_circle_parseval
end BaurAnnulus
