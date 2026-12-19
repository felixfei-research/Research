import ZwartWindowSeparator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

variable {Exc Ω : Type*} [MeasurableSpace Exc] [MeasurableSpace Ω]

def allowedStarts (life : Exc→ℝ) (ℓ : ℝ) : Set (Exc×ℝ) :=
  {p | 0≤p.2 ∧ p.2<life p.1-ℓ}

lemma allowed_measurable {life : Exc→ℝ} (hζ : Measurable life) (ℓ : ℝ) :
    MeasurableSet (allowedStarts life ℓ) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((hζ.comp measurable_fst).sub measurable_const))

def rawRootLaw (ν : Measure Exc) (life : Exc→ℝ) (ℓ : ℝ) (win : Exc×ℝ→Ω) : Measure Ω :=
  Measure.map win ((ν.prod volume).restrict (allowedStarts life ℓ))

def meanDuration (ν : Measure Exc) (life : Exc→ℝ) := ∫⁻ e, ENNReal.ofReal (life e) ∂ν

def rootLaw (ν : Measure Exc) (life : Exc→ℝ) (ℓ : ℝ) (win : Exc×ℝ→Ω) : Measure Ω :=
  (meanDuration ν life)⁻¹ • rawRootLaw ν life ℓ win

lemma win_measure_apply (ν : Measure Exc) (life : Exc→ℝ) (ℓ : ℝ) (win : Exc×ℝ→Ω)
    (hwin : Measurable win) {A : Set Ω} (hA : MeasurableSet A) :
    rawRootLaw ν life ℓ win A =
      (ν.prod volume) (win ⁻¹' A ∩ allowedStarts life ℓ) := by
  rw [rawRootLaw,Measure.map_apply hwin hA,Measure.restrict_apply (hwin hA)]

lemma win_measure_finite (ν : Measure Exc) (life : Exc→ℝ) (ζm : Measurable life)
    (ℓ : ℝ) (hℓ : 0≤ℓ) (win : Exc×ℝ→Ω) (hwin : Measurable win)
    (hTop : meanDuration ν life ≠ ⊤) :
    IsFiniteMeasure (rootLaw ν life ℓ win) := by
  have hm : (ν.prod volume) (allowedStarts life ℓ) ≤ meanDuration ν life := by
    rw [Measure.prod_apply (allowed_measurable ζm ℓ)]
    apply lintegral_mono
    intro e
    change volume (Ico 0 (life e-ℓ)) ≤ ENNReal.ofReal (life e)
    rw [Real.volume_Ico,sub_zero]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ hℓ)
  refine ⟨?_⟩
  rw [rootLaw,Measure.smul_apply,win_measure_apply ν life ℓ win hwin MeasurableSet.univ,
    Set.preimage_univ,Set.univ_inter,smul_eq_mul]
  by_cases h0 : meanDuration ν life=0
  · rw [show (ν.prod volume) (allowedStarts life ℓ)=0 from le_antisymm (hm.trans_eq h0) bot_le,mul_zero]
    exact ENNReal.zero_lt_top
  · exact lt_of_le_of_lt (mul_le_mul_left' hm _) ((ENNReal.inv_mul_cancel h0 hTop).symm ▸ ENNReal.one_lt_top)

lemma win_measurable_sections {ν : Measure Exc} {life : Exc→ℝ} {ℓ : ℝ} {win : Exc×ℝ→Ω}
    (hζ : Measurable life) (hW : Measurable win) {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (fun e=> volume (Prod.mk e ⁻¹' (win ⁻¹' A ∩ allowedStarts life ℓ))) :=
  measurable_measure_prodMk_left ((hW hA).inter (allowed_measurable hζ ℓ))

theorem actual_root_positive {ν : Measure Exc} {life : Exc→ℝ} {ℓ : ℝ} {win : Exc×ℝ→Ω}
    (hζ : Measurable life) (hW : Measurable win) (hMean0 : meanDuration ν life≠0)
    (hMeanTop : meanDuration ν life≠⊤) {A : Set Ω} (hA : MeasurableSet A)
    (ex : Set Exc) (hEx : 0<ν ex)
    (hInterval : ∀ e∈ex, ∃ a b, a<b ∧ Ioo a b ⊆
      Prod.mk e ⁻¹' (win ⁻¹' A ∩ allowedStarts life ℓ)) :
    0<rootLaw ν life ℓ win A := by
  rw [rootLaw,Measure.smul_apply,smul_eq_mul,win_measure_apply ν life ℓ win hW hA,
    Measure.prod_apply ((hW hA).inter (allowed_measurable hζ ℓ))]
  apply ENNReal.mul_pos (ENNReal.inv_pos.mpr hMeanTop).ne'
  apply ne_of_gt
  apply (lintegral_pos_iff_support (win_measurable_sections (ℓ:=ℓ) (ν:=ν) hζ hW hA)).mpr
  refine hEx.trans_le (measure_mono ?_)
  intro e he
  obtain ⟨a,b,hab,hs⟩ := hInterval e he
  have hpos : 0<volume (Ioo a b) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (hpos.trans_le (measure_mono hs)).ne'

theorem actual_root_zero {ν : Measure Exc} {life : Exc→ℝ} {ℓ : ℝ} {win : Exc×ℝ→Ω}
    (hζ : Measurable life) (hW : Measurable win) {A : Set Ω} (hA : MeasurableSet A)
    (hNull : ∀ᵐ e ∂ν, ∀ t, (e,t)∈allowedStarts life ℓ → win (e,t)∉A) :
    rootLaw ν life ℓ win A=0 := by
  rw [rootLaw,Measure.smul_apply,smul_eq_mul,win_measure_apply ν life ℓ win hW hA,
    Measure.prod_apply ((hW hA).inter (allowed_measurable hζ ℓ))]
  have h0 : (fun e=>volume (Prod.mk e ⁻¹' (win ⁻¹' A ∩ allowedStarts life ℓ))) =ᵐ[ν] fun _=>0 := by
    filter_upwards [hNull] with e he
    have he' : (Prod.mk e ⁻¹' (win ⁻¹' A ∩ allowedStarts life ℓ))=∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      exact fun t ht => he t ht.2 ht.1
    simp [he']
  rw [lintegral_congr_ae h0,lintegral_zero,mul_zero]
end
end ZwartFixed
