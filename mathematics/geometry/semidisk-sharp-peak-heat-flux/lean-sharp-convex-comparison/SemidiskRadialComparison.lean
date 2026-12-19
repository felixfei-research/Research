import SemidiskWeakWronskian
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology NNReal

def angularW (A J A₁ J₁ : ℝ→ℝ) (r : ℝ) := r*(J r*A₁ r-J₁ r*A r)

theorem quotient_mono_of_ae_wr (A J A₁ J₁ : ℝ→ℝ) (R : ℝ)
    (hpos : ∀ r∈Ioo (0:ℝ) R,0<J r)
    (hJ : ∀ r∈Ioo (0:ℝ) R,HasDerivAt J (J₁ r) r)
    (hA : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) R)),HasDerivAt A (A₁ r) r)
    (hlip : ∀ a∈Ioo (0:ℝ) R,∀ b∈Ioo (0:ℝ) R,a≤b → ∃ C : ℝ≥0,
      LipschitzOnWith C (fun r=>A r/J r) (Icc a b))
    (hW : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) R)),0≤angularW A J A₁ J₁ r) :
    MonotoneOn (fun r=>A r/J r) (Ioo (0:ℝ) R) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  let f (r : ℝ) := A r/J r
  let F (r : ℝ) := f (projIcc a b hab r)
  obtain ⟨C,hC⟩ := hlip a ha b hb hab
  have hLip : LipschitzWith C F := by
    intro r t
    exact (hC (projIcc a b hab r).2 (projIcc a b hab t).2).trans
      (mul_le_mul_left' (by simpa only [ENNReal.coe_one,one_mul] using LipschitzWith.projIcc hab r t) _)
  have hP (r) (hr : r∈Icc a b) : F r=f r := by simp [F,projIcc_of_mem hab hr]
  have hI : Ioo a b⊆Ioo 0 R := fun r hr=>⟨ha.1.trans hr.1,hr.2.trans hb.2⟩
  have hpos' : ∀ᵐ r ∂(volume.restrict (Ioo a b)),0≤lineDeriv ℝ F r 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI hW,
      ae_restrict_of_ae_restrict_of_subset hI hA,
      ae_restrict_mem measurableSet_Ioo] with r hWr hAr hr
    have hrR := hI hr
    have hj := hpos r hrR
    have hd0 := hAr.div (hJ r hrR) hj.ne'
    have hd : HasDerivAt F ((A₁ r * J r - A r * J₁ r) / J r ^ 2) r := by
      apply hd0.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hP x ⟨hx.1.le,hx.2.le⟩
    have hh := (hd.hasFDerivAt.hasLineDerivAt (1:ℝ)).lineDeriv
    rw [hh]
    change 0≤(1:ℝ)*((A₁ r * J r - A r * J₁ r) / J r ^ 2)
    rw [one_mul]
    apply div_nonneg _ (sq_nonneg _)
    unfold angularW at hWr
    have q := nonneg_of_mul_nonneg_right hWr hrR.1
    linarith only [q,mul_comm (J r) (A₁ r),mul_comm (J₁ r) (A r)]
  have h0 : 0≤∫ r in a..b,lineDeriv ℝ F r 1 := by
    rw [intervalIntegral.integral_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    exact integral_nonneg_of_ae hpos'
  rw [lipschitz_integral_lineDeriv_FTC hLip hab,hP a ⟨le_rfl,hab⟩,hP b ⟨hab,le_rfl⟩] at h0
  exact sub_nonneg.1 h0

/-- The two classical ODE identities are checked by algebra after applying
the weak Green and compact-support first-derivative identities. No positive
Wronskian, pointwise second derivative of A, or comparison is supplied. -/
theorem weak_wronskian_algebra (A J A₁ J₁ c : ℝ→ℝ) (R : ℝ)
    (hyp : ∀ a b p q,0<a → a<b → b≤p → p<q → q<R →
       (∫ r, -(r*A₁ r*(J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r))+
         c r*A r*J r*radialTrap a b p q r)≥0)
    (ibp : ∀ a b p q,0<a → a<b → b≤p → p<q → q<R →
       (∫ r, (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
         r*J₁ r*A r*stepDerivative a b p q r)=0)
    (hInt : ∀ a b p q,0<a → a<b → b≤p → p<q → q<R →
       Integrable (fun r => -(r*A₁ r*(J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r))+
         c r*A r*J r*radialTrap a b p q r) ∧
       Integrable (fun r => (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
         r*J₁ r*A r*stepDerivative a b p q r)) :
    ∀ a b p q,0<a → a<b → b≤p → p<q → q<R →
      (∫ r,angularW A J A₁ J₁ r*stepDerivative a b p q r)≤0 := by
  intro a b p q ha hab hbp hpq hq
  obtain ⟨h1,h2⟩ := hInt a b p q ha hab hbp hpq hq
  have hf := hyp a b p q ha hab hbp hpq hq
  have he := ibp a b p q ha hab hbp hpq hq
  have ht : (∫ r,-(angularW A J A₁ J₁ r*stepDerivative a b p q r)) =
      (∫ r, -(r*A₁ r*(J₁ r*radialTrap a b p q r+J r*stepDerivative a b p q r))+
         c r*A r*J r*radialTrap a b p q r) +
      (∫ r, (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
         r*J₁ r*A r*stepDerivative a b p q r) := by
    rw [← integral_add h1 h2]
    apply integral_congr_ae
    filter_upwards with r
    unfold angularW
    ring
  rw [integral_neg] at ht
  linarith only [hf,he,ht]

#print axioms quotient_mono_of_ae_wr
#print axioms weak_wronskian_algebra
end SemidiskModel

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem bessel_compact_weak_ibp
    (A A₁ J J₁ c : ℝ→ℝ) {a b p q : ℝ} (hab : a<b) (hbp : b≤p) (hpq : p<q)
    (hA : ∀ᵐ r ∂(volume.restrict (Ioo a q)),HasDerivAt A (A₁ r) r)
    (hJ : ∀ r∈Ioo a q,HasDerivAt (fun s=>s*J₁ s) (-c r*J r) r)
    (hLip : ∃ C : ℝ≥0,LipschitzWith C
      (fun r=>r*J₁ r*A r*radialTrap a b p q r)) :
    (∫ r,(r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
        r*J₁ r*A r*stepDerivative a b p q r)=0 := by
  obtain ⟨C,hC⟩ := hLip
  have haq : a<q := hab.trans_le (hbp.trans hpq.le)
  have ha0 : radialTrap a b p q a=0 := by
    unfold radialTrap
    rw [radialRamp_at_left hab le_rfl,radialRamp_at_left hpq (hab.le.trans hbp),sub_self]
  have hq0 : radialTrap a b p q q=0 := by
    unfold radialTrap
    rw [radialRamp_at_right hab (hbp.trans hpq.le),radialRamp_at_right hpq le_rfl,sub_self]
  have hf := lipschitz_integral_lineDeriv_FTC hC haq.le
  simp only [ha0,hq0,mul_zero,sub_zero] at hf
  rw [intervalIntegral.integral_of_le haq.le,← restrict_Ioo_eq_restrict_Ioc] at hf
  let F (r : ℝ) := (r*J₁ r*A₁ r-c r*J r*A r)*radialTrap a b p q r+
    r*J₁ r*A r*stepDerivative a b p q r
  have hE : ∀ᵐ r ∂(volume.restrict (Ioo a q)),
      lineDeriv ℝ (fun r=>r*J₁ r*A r*radialTrap a b p q r) r 1 = F r := by
    have ha : ∀ᵐ r : ℝ ∂(volume.restrict (Ioo a q)),r≠b :=
      (show ∀ᵐ r : ℝ ∂volume,r≠b by rw [ae_iff]; simp).filter_mono (ae_mono (Measure.restrict_le_self))
    have hb : ∀ᵐ r : ℝ ∂(volume.restrict (Ioo a q)),r≠p :=
      (show ∀ᵐ r : ℝ ∂volume,r≠p by rw [ae_iff]; simp).filter_mono (ae_mono (Measure.restrict_le_self))
    filter_upwards [hA,ha,hb,ae_restrict_mem measurableSet_Ioo] with r hAr hrb hrp hr
    have hD := ((hJ r hr).mul hAr).mul (radialTrap_hasDeriv hab hpq hr.1.ne' hrb hrp hr.2.ne)
    have hL := (hD.hasFDerivAt.hasLineDerivAt (1:ℝ)).lineDeriv
    calc
      _ = _ := hL
      _ = F r := by
        change (1:ℝ)*_ = F r
        simp only [F,Pi.mul_apply]
        ring
  rw [integral_congr_ae hE] at hf
  have hFor : Function.support F ⊆ Ioo a q := by
    intro r hr
    by_contra hn
    rw [Function.mem_support] at hr
    apply hr
    unfold F
    have hstep₁ : r∉ Ioo a b := fun h=>hn ⟨h.1,h.2.trans_le (hbp.trans hpq.le)⟩
    have hstep₂ : r∉ Ioo p q := fun h=>hn ⟨(hab.le.trans hbp).trans_lt h.1,h.2⟩
    rw [stepDerivative,indicator_of_notMem hstep₁,indicator_of_notMem hstep₂,sub_self,mul_zero,add_zero]
    have hn' : r≤a ∨ q≤r := by
      by_contra h
      apply hn
      push_neg at h
      exact h
    rcases hn' with hl|hh
    · unfold radialTrap
      rw [radialRamp_at_left hab hl,radialRamp_at_left hpq (hl.trans (hab.le.trans hbp)),sub_self,mul_zero]
    · unfold radialTrap
      rw [radialRamp_at_right hab (hbp.trans (hpq.le.trans hh)),radialRamp_at_right hpq hh,sub_self,mul_zero]
  have he : (∫ r,F r) = ∫ r in Ioo a q,F r := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hm : r∈Ioo a q
    · simp [hm]
    · rw [indicator_of_notMem hm]
      by_contra hz
      exact hm (hFor hz)
  exact he.trans hf

#print axioms bessel_compact_weak_ibp
end SemidiskModel
