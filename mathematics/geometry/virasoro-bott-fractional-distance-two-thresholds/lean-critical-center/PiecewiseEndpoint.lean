import CriticalEndpoint

open Set MeasureTheory Filter
namespace VirasoroCritical

theorem antitone_off_finset (S : Finset ℝ) {f : ℝ → ℝ}
    {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, t ∉ S → ∃ v ≤ 0, HasDerivAt f v t) :
    AntitoneOn f (Icc a b) := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · intro t ht
      obtain ⟨v,hv,hd⟩ := h t (by simpa using ht) (by simp)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨v,hv,hd⟩ := h t (by simpa using ht) (by simp)
      simpa [hd.deriv] using hv
  | @insert z S hz IH =>
    by_cases hZ : z ∈ Ioo a b
    · have hL : AntitoneOn f (Icc a z) := IH (hcont.mono (Icc_subset_Icc_right hZ.2.le))
        (fun t ht hn => h t ⟨ht.1,ht.2.trans hZ.2⟩ (by simp [hn,ne_of_lt ht.2]))
      have hR : AntitoneOn f (Icc z b) := IH (hcont.mono (Icc_subset_Icc_left hZ.1.le))
        (fun t ht hn => h t ⟨hZ.1.trans ht.1,ht.2⟩ (by simp [hn,ne_of_gt ht.1]))
      intro x hx y hy hxy
      by_cases hyz : y ≤ z
      · exact hL ⟨hx.1,hxy.trans hyz⟩ ⟨hy.1,hyz⟩ hxy
      · by_cases hzx : z ≤ x
        · exact hR ⟨hzx,hx.2⟩ ⟨hzx.trans hxy,hy.2⟩ hxy
        · exact (hR ⟨le_rfl,hZ.2.le⟩ ⟨le_of_not_ge hyz,hy.2⟩ (le_of_not_ge hyz)).trans
            (hL ⟨hx.1,le_of_not_ge hzx⟩ ⟨hZ.1.le,le_rfl⟩ (le_of_not_ge hzx))
    · exact IH hcont (fun t ht hn => h t ht (by
        have hnz : t ≠ z := fun htz => hZ (htz ▸ ht)
        simp [hnz,hn]))

theorem integral_eq_sub_off_finset (S : Finset ℝ) {f f' : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hi : IntervalIntegrable f' volume a b)
    (h : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt f (f' t) t) :
    (∫ t in a..b, f' t) = f b - f a := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
      (fun t ht => h t ht (by simp)) hi
  | @insert z S hz IH =>
    by_cases hZ : z ∈ Ioo a b
    · have hiL : IntervalIntegrable f' volume a z := hi.mono_set <| by
        rw [uIcc_of_le hZ.1.le,uIcc_of_le hab]; exact Icc_subset_Icc_right hZ.2.le
      have hiR : IntervalIntegrable f' volume z b := hi.mono_set <| by
        rw [uIcc_of_le hZ.2.le,uIcc_of_le hab]; exact Icc_subset_Icc_left hZ.1.le
      have HL := IH hZ.1.le (hcont.mono (Icc_subset_Icc_right hZ.2.le)) hiL
        (fun t ht hn => h t ⟨ht.1,ht.2.trans hZ.2⟩ (by simp [hn,ne_of_lt ht.2]))
      have HR := IH hZ.2.le (hcont.mono (Icc_subset_Icc_left hZ.1.le)) hiR
        (fun t ht hn => h t ⟨hZ.1.trans ht.1,ht.2⟩ (by simp [hn,ne_of_gt ht.1]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR,HL,HR]
      ring
    · exact IH hab hcont hi (fun t ht hn => h t ht (by
        have hnz : t ≠ z := fun htz => hZ (htz ▸ ht)
        simp [hnz,hn]))

#print axioms antitone_off_finset
#print axioms integral_eq_sub_off_finset
theorem piecewise_transport_comparison (S : Finset ℝ)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {U u B b : ℝ → ℝ}
    (hUc : ContinuousOn U (Icc 0 T)) (hBc : ContinuousOn B (Icc 0 T))
    (hU : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt U (u t) t)
    (hB : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt B (b t) t)
    (hU0 : U 0 = 0)
    (hUpos : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (hupos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hdiff : ∀ t ∈ Ioo 0 T, t ∉ S → b t ≤ u t + C * u t * B t) :
    B T ≤ (B 0 + U T) * Real.exp (C * U T) := by
  let F := fun t => B t * Real.exp (-C * U t) - U t
  have hF (t : ℝ) (ht : t ∈ Ioo 0 T) (hn : t ∉ S) : HasDerivAt F
      ((b t - C * u t * B t) * Real.exp (-C * U t) - u t) t := by
    have hp := ((hB t ht hn).mul (((hU t ht hn).const_mul (-C)).exp)).sub (hU t ht hn)
    convert hp using 1 <;> ring
  have hanti : AntitoneOn F (Icc 0 T) := by
    apply antitone_off_finset S
    · exact (hBc.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hUc))).sub hUc
    · intro t ht hn
      have ht' := Ioo_subset_Icc_self ht
      refine ⟨_,?_,hF t ht hn⟩
      have he : Real.exp (-C * U t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC (hUpos t ht')])
      have hh : b t - C * u t * B t ≤ u t := by linarith [hdiff t ht hn]
      have hm := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-C * U t))
      have hm2 := mul_le_mul_of_nonneg_left he (hupos t ht')
      linarith
  have H := hanti (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)
    (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩) hT
  dsimp [F] at H
  rw [hU0, mul_zero, Real.exp_zero, mul_one, sub_zero] at H
  have H' : B T * Real.exp (-C * U T) ≤ B 0 + U T := by linarith
  rw [neg_mul, Real.exp_neg] at H'
  exact (div_le_iff₀ (Real.exp_pos _)).mp (by simpa [div_eq_mul_inv] using H')
theorem piecewise_sqrt_energy_bound (S : Finset ℝ)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {U u E e : ℝ → ℝ}
    (hUc : ContinuousOn U (Icc 0 T)) (hEc : ContinuousOn E (Icc 0 T))
    (hU : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt U (u t) t)
    (hE : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt E (e t) t)
    (hU0 : U 0 = 0) (hE0 : E 0 = 0)
    (hUpos : ∀ t ∈ Icc 0 T, 0 ≤ U t)
    (hupos : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hEpos : ∀ t, 0 ≤ E t)
    (hdiff : ∀ t ∈ Ioo 0 T, t ∉ S → e t ≤ 2 * u t * Real.sqrt (E t) + 2 * C * u t * E t) :
    Real.sqrt (E T) ≤ U T * Real.exp (C * U T) := by
  by_contra! hh
  have hx : 0 < Real.exp (C * U T) := Real.exp_pos _
  let δ := (Real.sqrt (E T) - U T * Real.exp (C * U T)) / (2 * Real.exp (C * U T))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  let B := fun t => Real.sqrt (E t + δ^2)
  have hB2 (t : ℝ) : B t ^ 2 = E t + δ^2 :=
    Real.sq_sqrt (by have := hEpos t; positivity)
  have hBpos (t : ℝ) : 0 < B t := Real.sqrt_pos.2 (by have := hEpos t; positivity)
  have hB (t : ℝ) (ht : t ∈ Ioo 0 T) (hn : t ∉ S) : HasDerivAt B (e t / (2 * B t)) t := by
    simpa [B] using ((hE t ht hn).add_const (δ^2)).sqrt (by have := hEpos t; positivity)
  have hdom (t : ℝ) : Real.sqrt (E t) ≤ B t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hBc : ContinuousOn B (Icc 0 T) := (hEc.add continuousOn_const).sqrt
  have hcomp := piecewise_transport_comparison S hT hC hUc hBc hU hB hU0 hUpos hupos (by
    intro t ht hn
    have ht' := Ioo_subset_Icc_self ht
    apply (div_le_iff₀ (by have := hBpos t; positivity)).2
    have H1 := mul_le_mul_of_nonneg_left (hdom t) (show 0 ≤ 2 * u t by have := hupos t ht'; positivity)
    have H2 := mul_le_mul_of_nonneg_left (show E t ≤ B t ^ 2 by rw [hB2]; exact le_add_of_nonneg_right (sq_nonneg _))
      (show 0 ≤ 2 * C * u t by have := hupos t ht'; positivity)
    nlinarith [hdiff t ht hn])
  have hB0 : B 0 = δ := by simp [B,hE0, Real.sqrt_sq_eq_abs, abs_of_pos hδ]
  rw [hB0] at hcomp
  have heq : δ * Real.exp (C * U T) =
      (Real.sqrt (E T) - U T * Real.exp (C * U T)) / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hx]
  nlinarith [hdom T]
#print axioms piecewise_sqrt_energy_bound
end VirasoroCritical

namespace VirasoroCritical
theorem piecewise_critical_center_bound (S : Finset ℝ)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (A E e u v a p : ℝ → ℝ)
    (hA0 : A 0 = 0) (hE0 : E 0 = 0)
    (hAc : ContinuousOn A (Icc 0 T)) (hEc : ContinuousOn E (Icc 0 T))
    (hEpos : ∀ t, 0 ≤ E t) (hupos : ∀ t, 0 ≤ u t)
    (hfull : ∀ t, u t ^ 2 ≤ v t ^ 2)
    (hu : IntervalIntegrable u volume 0 T) (hum : StronglyMeasurable u)
    (hucont : ∀ t ∈ Ioo 0 T, t ∉ S → ContinuousAt u t)
    (ha : IntervalIntegrable a volume 0 T) (hp : IntervalIntegrable p volume 0 T)
    (hLi : IntervalIntegrable (fun t => Real.sqrt (v t^2+a t^2)) volume 0 T)
    (hA : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt A (a t + (1/2:ℝ)*p t) t)
    (hE : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivAt E (e t) t)
    (hdiff : ∀ t ∈ Ioo 0 T, t ∉ S → e t ≤ 2*u t*Real.sqrt (E t) + 2*C*u t*E t)
    (hpair : ∀ t ∈ Ioo 0 T, t ∉ S → |p t| ≤ 2*C*u t*Real.sqrt (E t)) :
    let L := ∫ t in 0..T, Real.sqrt (v t^2+a t^2)
    |A T| ≤ L + C*L^2*Real.exp (C*L) := by
  dsimp only
  let l := fun t => Real.sqrt (v t^2+a t^2)
  let L := ∫ t in 0..T, l t
  let U := fun t => ∫ s in (0:ℝ)..t, u s
  have hu' (t) (ht : t ∈ Icc 0 T) : IntervalIntegrable u volume 0 t := hu.mono_set (by
    rw [uIcc_of_le hT,uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hu'' (t) (ht : t ∈ Ioo 0 T) (hS : t ∉ S) : HasDerivAt U (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hu' t (Ioo_subset_Icc_self ht))
      hum.stronglyMeasurableAtFilter (hucont t ht hS)
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hT (fun t => Real.sqrt_nonneg _)
  have hUL : U T ≤ L := intervalIntegral.integral_mono_on hT hu hLi (fun t _ => by
    apply (Real.le_sqrt (hupos t) (by positivity)).2
    exact (hfull t).trans (le_add_of_nonneg_right (sq_nonneg _)))
  have hU0 (t) (ht : t ∈ Icc 0 T) : 0 ≤ U t := intervalIntegral.integral_nonneg_of_forall ht.1 hupos
  have hUM (t) (ht : t ∈ Icc 0 T) : U t ≤ L := by
    refine le_trans ?_ hUL
    have hleft := hu' t ht
    have hright : IntervalIntegrable u volume t T := hu.mono_set (by
      rw [uIcc_of_le ht.2,uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)
    change (∫ s in (0:ℝ)..t,u s) ≤ ∫ s in (0:ℝ)..T,u s
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall ht.2 hupos)
  have hUc : ContinuousOn U (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using (intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc)
  have hEbound (t) (ht : t ∈ Icc 0 T) : Real.sqrt (E t) ≤ U t * Real.exp (C*U t) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    exact piecewise_sqrt_energy_bound S ht.1 hC (hUc.mono hsub) (hEc.mono hsub)
      (fun s hs => hu'' s (hsub' hs)) (fun s hs => hE s (hsub' hs))
      (by simp [U]) hE0 (fun s hs => hU0 s (hsub hs))
      (fun s hs => hupos s) hEpos (fun s hs => hdiff s (hsub' hs))
  let D := 2*C*L*Real.exp (C*L)
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hpb (t) (ht : t ∈ Ioo 0 T) (hn : t ∉ S) : |p t| ≤ D * u t := by
    have ht' := Ioo_subset_Icc_self ht
    have hval := (hEbound t ht').trans (mul_le_mul
      (hUM t ht') (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hUM t ht') hC))
      (Real.exp_nonneg _) hL0)
    calc
      _ ≤ 2*C*u t*Real.sqrt (E t) := hpair t ht hn
      _ ≤ 2*C*u t*(L*Real.exp (C*L)) := mul_le_mul_of_nonneg_left hval
        (mul_nonneg (mul_nonneg (by norm_num) hC) (hupos t))
      _ = _ := by dsimp [D]; ring
  have hpae : (fun t => |p t|) ≤ᵐ[volume.restrict (Icc 0 T)] (fun t => D*u t) := by
    let s := insert 0 (insert T S)
    have hn : ∀ᵐ t ∂volume, t ∉ s := by
      refine ae_iff.mpr ?_
      simpa only [not_not] using s.measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hn] with t ht hnt
    have hnt' : t ≠ 0 ∧ t ≠ T ∧ t ∉ S := by simpa [s] using hnt
    exact hpb t ⟨lt_of_le_of_ne ht.1 (Ne.symm hnt'.1),lt_of_le_of_ne ht.2 hnt'.2.1⟩ hnt'.2.2
  have hpI := intervalIntegral.integral_mono_ae_restrict hT hp.abs (hu.const_mul D) hpae
  rw [intervalIntegral.integral_const_mul] at hpI
  have hpB : |∫ t in 0..T, p t| ≤ D*L :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans
      (hpI.trans (mul_le_mul_of_nonneg_left hUL hD0))
  have haI : (∫ t in 0..T, |a t|) ≤ L := by
    apply intervalIntegral.integral_mono_on hT ha.abs hLi
    intro t _
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have haB : |∫ t in 0..T, a t| ≤ L :=
    (intervalIntegral.abs_integral_le_integral_abs hT).trans haI
  have hAeq := integral_eq_sub_off_finset S hT hAc (ha.add (hp.const_mul (1/2:ℝ))) hA
  rw [hA0,sub_zero,intervalIntegral.integral_add ha (hp.const_mul _),
      intervalIntegral.integral_const_mul] at hAeq
  rw [← hAeq]
  calc
    _ ≤ |∫ t in 0..T,a t| + |(1/2:ℝ)*(∫ t in 0..T,p t)| := abs_add_le _ _
    _ ≤ L + (1/2:ℝ)*(D*L) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      exact add_le_add haB (mul_le_mul_of_nonneg_left hpB (by norm_num))
    _ = _ := by dsimp [D,L,l]; ring
#print axioms piecewise_critical_center_bound
end VirasoroCritical

namespace VirasoroCritical
theorem positive_radius_from_center_bound {A C : ℝ} (hA : A ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 ≤ L →
      |A| ≤ L + C*L^2*Real.exp (C*L) → ε ≤ L := by
  let f := fun L : ℝ => L + C*L^2*Real.exp (C*L)
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = 0 := by simp [f]
  obtain ⟨ε,hε,h⟩ := (Metric.continuousAt_iff.mp hf.continuousAt) |A| (abs_pos.mpr hA)
  refine ⟨ε,hε,fun L hL hb => ?_⟩
  by_contra! hLt
  have HH := h (show dist L 0 < ε by simpa [Real.dist_eq,abs_of_nonneg hL] using hLt)
  rw [Real.dist_eq,h0,sub_zero] at HH
  exact (not_lt_of_ge (hb.trans (le_abs_self _))) HH
#print axioms positive_radius_from_center_bound
end VirasoroCritical
