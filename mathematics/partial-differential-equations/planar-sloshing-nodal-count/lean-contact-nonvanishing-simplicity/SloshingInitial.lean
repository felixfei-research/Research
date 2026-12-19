import SloshingPower
import SloshingTrace
import Mathlib.Analysis.MeanInequalities

open MeasureTheory Set Filter
namespace SloshingContact

set_option maxHeartbeats 800000

theorem reflected_integrable {f : ℝ → ℝ} (h : IntegrableOn f (Iio 0)) :
    IntegrableOn (fun x => f (-x)) (Ioi (0:ℝ)) := by
  have hm := MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume : Measure ℝ))
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Iio 0)
  have hs : (fun x : ℝ => -x) ⁻¹' Iio (0:ℝ) = Ioi 0 := by
    apply Set.ext
    intro x
    change -x < (0:ℝ) ↔ 0 < x
    exact neg_lt_zero
  rw [hs] at hm
  exact hm.2 h

theorem physical_far_flux (a w : ℝ → ℝ) (lam K : ℝ) (hlam : 0 < lam)
    (ha : Measurable a) (hwM : Measurable w)
    (hw : ∀ t ≥ (1:ℝ), 0 ≤ w t ∧ w t ≤ K)
    (hi : IntegrableOn w (Ici (1:ℝ)))
    (hm : IntegrableOn (fun t => w t * a t^2) (Ici (1:ℝ))) :
    IntegrableOn (fun t => |lam*w t*a t|) (Ici (1:ℝ)) ∧
    IntegrableOn (fun t => |lam*w t*a t|^(2:ℕ)) (Ici (1:ℝ)) := by
  have hme := (hwM.const_mul lam).mul ha
  constructor
  · apply Integrable.mono' ((hi.add hm).const_mul (lam/2)) hme.norm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    obtain ⟨hn,_⟩ := hw t ht
    simp only [Real.norm_eq_abs]
    rw [abs_abs, abs_mul, abs_mul, abs_of_pos hlam, abs_of_nonneg hn]
    change _ ≤ (lam/2) * (w t + w t * a t^2)
    have h2 : (2:ℝ)*|a t| ≤ 1+a t^2 := by nlinarith [sq_nonneg (|a t|-1), sq_abs (a t)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hlam.le hn)]
  · apply Integrable.mono' (hm.const_mul (lam^2*K)) (hme.norm.pow_const (2:ℕ)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    obtain ⟨hn,hK⟩ := hw t ht
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), sq_abs]
    change (lam*w t*a t)^2 ≤ (lam^2*K)*(w t*a t^2)
    calc
      _ = (lam^2*(w t*a t^2)) * w t := by ring
      _ ≤ (lam^2*(w t*a t^2)) * K := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by ring

theorem physical_initial_flux_integrable (a w : ℝ → ℝ) (lam p : ℝ)
    (hlam : 0 < lam) (hp : 1 < p) (ha : Measurable a) (hwM : Measurable w)
    (hw : ∀ t > 0, 0 < w t)
    (hwP : IntegrableOn (fun t => w t ^ p) (Ioi (0:ℝ)))
    (hm : IntegrableOn (fun t => w t * a t^2) (Ioi (0:ℝ))) :
    let q := 2*p/(p+1)
    1 < q ∧ q < 2 ∧ IntegrableOn (fun t => |lam*w t*a t| ^ q) (Ioi (0:ℝ)) := by
  dsimp only
  let q := 2*p/(p+1)
  have hp1 : 0 < p+1 := by linarith
  have hq1 : 1 < q := (lt_div_iff₀ hp1).2 (by linarith)
  have hq2 : q < 2 := (div_lt_iff₀ hp1).2 (by linarith)
  have hq0 : 0 ≤ q := by linarith
  refine ⟨hq1,hq2,?_⟩
  have hqrel : p*(1-q/2) = q/2 := by dsimp [q]; field_simp; ring
  have hM := ((hm.const_mul (q/2)).add (hwP.const_mul (1-q/2))).const_mul (lam^q)
  have hme := (((hwM.const_mul lam).mul ha).norm.pow_const q)
  apply Integrable.mono' hM (by simpa [Real.norm_eq_abs] using hme.aestronglyMeasurable (μ := volume.restrict (Ioi (0:ℝ))))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hnp := hw t ht0
  have hn := hnp.le
  have hwa : 0 ≤ w t*a t^2 := by positivity
  change ‖|lam*w t*a t|^q‖ ≤ lam^q * (q/2*(w t*a t^2) + (1-q/2)*(w t^p))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  rw [abs_mul, abs_of_nonneg (mul_nonneg hlam.le hn)]
  have hY := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := q/2) (w₂ := 1-q/2) (p₁ := w t*a t^2) (p₂ := w t^p)
    (by linarith) (by linarith) hwa (by positivity) (by ring)
  have ha2 : (a t^2)^(q/2) = |a t|^q := by
    rw [← sq_abs (a t), ← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  have hw1 : (w t ^ p)^(1-q/2) = w t^(q/2) := by rw [← Real.rpow_mul hn, hqrel]
  calc
    _ = lam^q * ((w t*a t^2)^(q/2) * (w t^p)^(1-q/2)) := by
      rw [Real.mul_rpow (mul_nonneg hlam.le hn) (abs_nonneg _), Real.mul_rpow hlam.le hn,
        Real.mul_rpow hn (sq_nonneg _), ha2, hw1]
      have hW : w t ^ q = w t ^ (q/2) * w t ^ (q/2) := by
        rw [← Real.rpow_add hnp]
        congr 1
        ring
      rw [hW]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hY (by positivity)

theorem contact_weight_integrable_power (w : ℝ → ℝ) (hwM : Measurable w)
    {θ K : ℝ} (ht0 : 0 < θ) (ht1 : θ < 1) (hw : ∀ t > 0, 0 < w t)
    (hFar : ∀ t ≥ 1, w t ≤ K) (hL1 : IntegrableOn w (Ioi (0:ℝ)))
    (hNear : PowerNear w (θ-1)) :
    ∃ p : ℝ, 1 < p ∧ IntegrableOn (fun t => w t ^ p) (Ioi (0:ℝ)) := by
  let p := 1+θ/2
  have hp : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hk : 0 ≤ K := (hw 1 zero_lt_one).le.trans (hFar 1 le_rfl)
  refine ⟨p,hp,?_⟩
  have he : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := by
    apply Set.ext
    intro t
    change (0<t) ↔ (0<t ∧ t<1) ∨ 1≤t
    constructor
    · intro ht
      rcases lt_or_ge t (1:ℝ) with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · linarith
  rw [he, integrableOn_union]
  constructor
  · have h := power_near_integrable w hwM hp0 (by dsimp [p]; nlinarith [sq_nonneg θ]) hNear
    apply Integrable.congr h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_nonneg (hw t ht.1).le]
  · have hS : Ici (1:ℝ) ⊆ Ioi 0 := fun x hx => (zero_lt_one : (0:ℝ)<1).trans_le (show (1:ℝ)≤x from hx)
    have hi := (hL1.mono_set hS).const_mul (K^(p-1))
    apply Integrable.mono' hi (hwM.pow_const p).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht' : 1 ≤ t := ht
    have hn := hw t (zero_lt_one.trans_le ht')
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      w t ^ p = w t ^ (p-1) * w t := by
        conv_lhs => rw [show p = (p-1)+1 by ring]
        rw [Real.rpow_add hn, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn.le (hFar t ht') (by linarith)) hn.le

end SloshingContact
