import SemidiskTrapezoid
import Mathlib.MeasureTheory.Covering.OneDim
noncomputable section
namespace SemidiskModel
open Set MeasureTheory Filter Metric
open scoped Topology NNReal

theorem ae_nonneg_of_positive_interval_integrals (f : ℝ→ℝ) (h : LocallyIntegrable f volume)
    (R : ℝ) (hp : ∀ a b,0<a → a<b → b<R → 0≤∫ x in a..b,f x) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) R)),0≤f x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
  filter_upwards [v.ae_tendsto_average h] with x hlim hx
  have ht := hlim.comp (Real.tendsto_Icc_vitaliFamily_right x)
  refine ge_of_tendsto ht ?_
  have hR : ∀ᶠ y : ℝ in 𝓝 x,y<R := Iio_mem_nhds hx.2
  filter_upwards [self_mem_nhdsWithin,
    hR.filter_mono (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x)] with y hy hyR
  have hy : x<y := hy
  change 0≤⨍ z in Icc x y,f z
  rw [setAverage_eq,← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le hy.le]
  exact smul_nonneg (by positivity) (hp x y hx.1 hy hyR)

/-- Testing with actual trapezoids yields the weak Wronskian sign without
assuming a Wronskian representative or twice differentiability of the moment. -/
theorem wronskian_sign_from_trapezoids (W : ℝ→ℝ) (hW : LocallyIntegrable W volume)
    (R : ℝ) (hR : 0<R)
    (near : ∀ ε>0,∃ δ>0,δ<R ∧ ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) δ)), |W x|≤ε)
    (weak : ∀ a b c d,0<a → a<b → b≤c → c<d → d<R →
      (∫ x,W x*stepDerivative a b c d x)≤0) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) R)),0≤W x := by
  apply ae_nonneg_of_positive_interval_integrals W hW R
  intro c d hc hcd hd
  by_contra hn
  have hneg : (∫ x in c..d,W x)/(d-c)<0 :=
    div_neg_of_neg_of_pos (lt_of_not_ge hn) (sub_pos.2 hcd)
  let ε := -((∫ x in c..d,W x)/(d-c))/2
  have hε : 0<ε := by unfold ε; linarith
  obtain ⟨δ,hδ,hδR,hae⟩ := near ε hε
  let b := min δ c / 2
  let a := b/2
  have hb : 0<b := by unfold b; positivity
  have ha : 0<a := by unfold a; positivity
  have hab : a<b := by unfold a; linarith
  have hbc : b≤c := (by unfold b; linarith [min_le_right δ c])
  have hbδ : b<δ := by unfold b; linarith [min_le_left δ c]
  have hs : Ioo a b⊆Ioo 0 δ := fun x hx=>⟨ha.trans hx.1,hx.2.trans hbδ⟩
  have hae' : ∀ᵐ x ∂(volume.restrict (Ioo a b)), -ε≤W x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hae] with x hx
    exact (abs_le.1 hx).1
  have hJ : -ε*(b-a) ≤ ∫ x in a..b,W x := by
    rw [intervalIntegral.integral_of_le hab.le,← restrict_Ioo_eq_restrict_Ioc]
    have H := integral_mono_ae
      (show Integrable (fun _ : ℝ=>-ε) (volume.restrict (Ioo a b)) from integrableOn_const measure_Ioo_lt_top.ne)
      ((hW.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self) hae'
    rw [setIntegral_const,smul_eq_mul] at H
    change (volume (Ioo a b)).toReal * -ε ≤ _ at H
    rw [Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)] at H
    simpa only [mul_comm] using H
  have E (p q : ℝ) (hpq : p<q) :
      (∫ x, W x*(Ioo p q).indicator (fun _ => (q-p)⁻¹) x) =
        (∫ x in p..q,W x)/(q-p) := by
    have hI : (fun x=>W x*(Ioo p q).indicator (fun _ => (q-p)⁻¹) x) =
      (Ioo p q).indicator (fun x=>W x*(q-p)⁻¹) := by
      ext x; by_cases hx : x∈Ioo p q <;> simp [hx]
    rw [hI,integral_indicator measurableSet_Ioo,integral_mul_const,restrict_Ioo_eq_restrict_Ioc,
       ← intervalIntegral.integral_of_le hpq.le,div_eq_mul_inv]
  have hI (p q : ℝ) :
      Integrable (fun x=>W x*(Ioo p q).indicator (fun _ => (q-p)⁻¹) x) volume := by
    have H : (fun x=>W x*(Ioo p q).indicator (fun _ => (q-p)⁻¹) x) =
      (Ioo p q).indicator (fun x=>W x*(q-p)⁻¹) := by
      ext x; by_cases hx : x∈Ioo p q <;> simp [hx]
    rw [H]
    have hwp : IntegrableOn W (Ioo p q) volume :=
      (hW.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
    exact (integrable_indicator_iff measurableSet_Ioo).2 (hwp.mul_const _)
  have hw := weak a b c d ha hab hbc hcd hd
  simp only [stepDerivative,mul_sub] at hw
  rw [integral_sub (hI a b) (hI c d),E a b hab,E c d hcd] at hw
  have hh : -ε≤(∫ x in a..b,W x)/(b-a) := (le_div_iff₀ (sub_pos.2 hab)).2 hJ
  unfold ε at hh
  linarith only [hw,hh,hneg]

#print axioms wronskian_sign_from_trapezoids
end SemidiskModel
