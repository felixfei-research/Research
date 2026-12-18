import CapMoments
import CapProductLimit
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace SphericalCap

lemma capped_weight_split (j : ℕ) (a x : ℝ) (hx : 0 < x) :
    cappedWeight j a x = x^((j:ℝ)-a) *
      (1 - (Ioc (0:ℝ) 1).indicator (fun x => 1-x^a) x) := by
  unfold cappedWeight
  by_cases hh : x ≤ 1
  · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hx,hh⟩),
      max_eq_left hh, Real.one_rpow, mul_one, show 1-(1-x^a)=x^a by ring,
      ← Real.rpow_add hx, show (j:ℝ)-a+a=j by ring, Real.rpow_natCast]
  · have hh' : 1 ≤ x := le_of_lt (lt_of_not_ge hh)
    rw [indicator_of_notMem (fun h : x ∈ Ioc (0:ℝ) 1 => hh h.2),
      sub_zero, mul_one, max_eq_right hh', sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast]

theorem actual_capped_integral_eq (n c j : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hj : -1 < (j:ℝ)-a) :
    (∫ x in Ioi (0:ℝ), scaledBeta c n x * cappedWeight j a x) =
      (∫ x in Ioi (0:ℝ), tilted c n ((j:ℝ)-a) x) -
        (∫ x in Ioc (0:ℝ) 1, tilted c n ((j:ℝ)-a) x * (1-x^a)) := by
  let g := tilted c n ((j:ℝ)-a)
  let l := (Ioc (0:ℝ) 1).indicator (fun x => g x * (1-x^a))
  have hig : Integrable g (volume.restrict (Ioi (0:ℝ))) := tilted_integrable n c _ hj
  have hil : Integrable l (volume.restrict (Ioi (0:ℝ))) := by
    apply hig.mono'
    · apply Measurable.aestronglyMeasurable
      unfold l g tilted scaledBeta
      fun_prop (disch := exact measurableSet_Ioc)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx' : 0 < x := hx
      have hgn : 0 ≤ g x := tilted_nonnegative n c _ hx'
      by_cases hh : x ∈ Ioc (0:ℝ) 1
      · dsimp only [l]
        have hpow := Real.rpow_le_one hx'.le hh.2 ha
        have hpos := Real.rpow_nonneg hx'.le a
        rw [indicator_of_mem hh, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgn (sub_nonneg.mpr hpow))]
        exact mul_le_of_le_one_right hgn (by linarith)
      · dsimp only [l]
        rw [indicator_of_notMem hh, norm_zero]
        exact hgn
  have he : (∫ x in Ioi (0:ℝ), scaledBeta c n x * cappedWeight j a x) =
      ∫ x in Ioi (0:ℝ), g x - l x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    dsimp only
    rw [capped_weight_split j a x hx']
    unfold l g tilted
    by_cases hm : x ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem hm, indicator_of_mem hm]
      ring
    · rw [indicator_of_notMem hm, indicator_of_notMem hm]
      ring
  rw [he, integral_sub hig hil]
  unfold l
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

#print axioms actual_capped_integral_eq
end SphericalCap
