import SteklovRadialFubini

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace SharpSteklov

def steklovPositiveSector (R : ℝ→ℝ) : Set (ℝ×ℝ) :=
  {p | 0<p.1 ∧ p.2/p.1∈Icc (-1:ℝ) 1 ∧ p.1<R (p.2/p.1)}

theorem steklov_sector_measurable {R : ℝ→ℝ} (hR : Measurable R) :
    MeasurableSet (steklovPositiveSector R) := by
  unfold steklovPositiveSector
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (((measurable_snd.div measurable_fst) measurableSet_Icc).inter
      (measurableSet_lt measurable_fst (hR.comp (measurable_snd.div measurable_fst))))

theorem steklov_sector_substitution (R : ℝ→ℝ) (hR : Measurable R)
    (g : ℝ×ℝ→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ r in Ioo (0:ℝ) (R t), ENNReal.ofReal r*g (r,r*t)) =
      ∫⁻ p in steklovPositiveSector R,g p := by
  let S:=steklovPositiveSector R
  have hS : MeasurableSet S:=steklov_sector_measurable hR
  let G:=S.indicator g
  have hG : Measurable G:=hg.indicator hS
  have HF := steklov_radial_fubini G hG
  have hMem (t r : ℝ) (hr : 0<r) :
      (r,r*t)∈S ↔ t∈Icc (-1:ℝ) 1∧r<R t := by
    change (0<r∧r*t/r∈Icc (-1:ℝ) 1∧r<R (r*t/r)) ↔ _
    rw [mul_comm r t,mul_div_cancel_right₀ _ hr.ne']
    simp [hr]
  have HL (t : ℝ) :
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*G (r,r*t)) =
        (Icc (-1:ℝ) 1).indicator (fun t=>∫⁻ r in Ioo (0:ℝ) (R t), ENNReal.ofReal r*g (r,r*t)) t := by
    by_cases ht : t∈Icc (-1:ℝ) 1
    · rw [indicator_of_mem ht]
      have hEq : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
          ENNReal.ofReal r*G (r,r*t)= (Iio (R t)).indicator
            (fun r=>ENNReal.ofReal r*g (r,r*t)) r := by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
        have he:=hMem t r hr
        by_cases h : r<R t
        · have hm : (r,r*t)∈S:=he.2 ⟨ht,h⟩
          simp [G,indicator_of_mem hm,indicator_of_mem (mem_Iio.mpr h)]
        · have hm : (r,r*t)∉S:=fun h'=>h (he.1 h').2
          simp [G,indicator_of_notMem hm,indicator_of_notMem (show r∉Iio (R t) from h)]
      rw [lintegral_congr_ae hEq,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
      rw [show Iio (R t)∩Ioi (0:ℝ)=Ioo 0 (R t) by ext r; simp [and_comm]]
    · rw [indicator_of_notMem ht]
      have hEq : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),ENNReal.ofReal r*G (r,r*t)=0 := by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
        have hm : (r,r*t)∉S:=fun h=>ht ((hMem t r hr).1 h).1
        simp [G,indicator_of_notMem hm]
      calc
        _=∫⁻ r in Ioi (0:ℝ),(0:ℝ≥0∞) := lintegral_congr_ae hEq
        _=0 := by simp
  simp_rw [HL,lintegral_indicator measurableSet_Icc] at HF
  have HR : (∫⁻ r in Ioi (0:ℝ), ∫⁻ y : ℝ,G (r,y)) = ∫⁻ p, G p := by
    rw [←lintegral_prod G hG.aemeasurable]
    have hprod : (volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ×ℝ)).restrict (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)) := by
      rw [Measure.volume_eq_prod]
      simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=volume) (ν:=volume) (Ioi (0:ℝ)) (univ:Set ℝ))
    rw [hprod,←lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
    apply lintegral_congr
    intro p
    by_cases hp : p∈Ioi (0:ℝ) ×ˢ (univ:Set ℝ)
    · rw [indicator_of_mem hp]
    · have hP : p∉S:=fun h=>hp ⟨h.1,mem_univ _⟩
      simp [G,indicator_of_notMem hp,indicator_of_notMem hP]
  rw [HR,lintegral_indicator hS] at HF
  exact HF

#print axioms steklov_sector_substitution
end SharpSteklov
