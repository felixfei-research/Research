import LLLLandauKernelCoefficient
import Mathlib.Analysis.Fourier.AddCircle
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter AddCircle
open scoped Topology ENNReal
set_option maxHeartbeats 800000

theorem landau_fourier_character {a L : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    (k : ℤ) (y : ℝ) :
    (fourier k (y : AddCircle L))=landauCharacter a k y := by
  rw [fourier_coe_apply]
  unfold landauCharacter
  congr 1
  have h : (a:ℂ)*(L:ℂ)=2*(Real.pi:ℂ) := by exact_mod_cast hd
  have hN : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  push_cast
  have E : (2*(Real.pi:ℂ))/(L:ℂ)=(a:ℂ) := (div_eq_iff hN).2 h.symm
  calc
    _ = I*(k:ℂ)*(2*(Real.pi:ℂ)/(L:ℂ))*(y:ℂ) := by ring
    _ = _ := by rw [E]; ring

theorem landau_interval_fourier_unique {a L : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    {f : ℝ→ℂ} (hf : Measurable f) (hLp : MemLp f 2 (landauLineMeasure L))
    (hcoef : ∀ k : ℤ, ∫ y, landauCharacter a k y*f y ∂landauLineMeasure L=0) :
    f =ᵐ[landauLineMeasure L] 0 := by
  letI : Fact (0<L) := ⟨hL⟩
  let g := AddCircle.liftIoc L 0 f
  have hg : Measurable g := by
    change Measurable (fun p : AddCircle L=>f ((AddCircle.measurableEquivIoc L 0 p):ℝ))
    exact hf.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc L 0).measurable)
  have ha : (fun y : ℝ => g (y : AddCircle L)) =ᵐ[landauLineMeasure L] f := by
    unfold landauLineMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact AddCircle.liftIoc_coe_apply (by simpa only [zero_add] using hy)
  have mp : MeasurePreserving (fun y : ℝ => (y:AddCircle L)) (landauLineMeasure L) volume := by
    simpa only [landauLineMeasure,zero_add] using AddCircle.measurePreserving_mk L 0
  have hgv : MemLp g 2 (volume:Measure (AddCircle L)) := by
    have H : MemLp (fun y : ℝ=>g (y:AddCircle L)) 2 (landauLineMeasure L) := hLp.ae_eq ha.symm
    have hc := (memLp_map_measure_iff (f:=fun y : ℝ=>(y:AddCircle L))
      (g:=g) (μ:=landauLineMeasure L) hg.aestronglyMeasurable mp.measurable.aemeasurable).2 H
    rwa [mp.map_eq] at hc
  have hvol : (volume:Measure (AddCircle L)) = ENNReal.ofReal L • haarAddCircle := volume_eq_smul_haarAddCircle
  have hh : (haarAddCircle:Measure (AddCircle L)) = (ENNReal.ofReal L)⁻¹ • volume := by
    rw [hvol,smul_smul,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top,one_smul]
  have hgH : MemLp g 2 (haarAddCircle:Measure (AddCircle L)) := by
    rw [hh]
    exact hgv.smul_measure (by simp only [ENNReal.inv_ne_top]; exact ENNReal.ofReal_ne_zero_iff.mpr hL)
  let G := hgH.toLp g
  have E (n : ℤ) : fourierCoeff g n=0 := by
    rw [fourierCoeff_eq_intervalIntegral g n 0,zero_add,intervalIntegral.integral_of_le hL.le]
    simp only [landau_fourier_character hL hd,smul_eq_mul]
    have H : (∫ y in Ioc 0 L, landauCharacter a (-n) y*g (y:AddCircle L)) =
       ∫ y,landauCharacter a (-n) y*f y ∂landauLineMeasure L :=
      integral_congr_ae (ha.mono fun y hy=>by simp only [hy])
    rw [H,hcoef]
    simp
  have EG (n : ℤ) : fourierCoeff G n=0 := by
    calc
      fourierCoeff G n = fourierCoeff g n := by
        unfold fourierCoeff
        apply integral_congr_ae
        filter_upwards [hgH.coeFn_toLp] with p hp
        change G p = g p at hp
        rw [hp]
      _ = 0 := E n
  have Gz : G=0 := by
    have H := hasSum_fourier_series_L2 G
    simp only [EG,zero_smul] at H
    exact H.unique hasSum_zero
  have hga : g =ᵐ[(haarAddCircle:Measure (AddCircle L))] 0 := by
    have H := hgH.coeFn_toLp
    change G =ᵐ[_] g at H
    rw [Gz] at H
    exact H.symm.trans (Lp.coeFn_zero ℂ 2 (haarAddCircle : Measure (AddCircle L)))
  have hgaV : g =ᵐ[(volume:Measure (AddCircle L))] 0 := by
    rw [hvol]
    exact Measure.ae_smul_measure hga _
  exact ha.symm.trans (mp.quasiMeasurePreserving.ae hgaV)

#print axioms landau_interval_fourier_unique
end
end LLLCharge
