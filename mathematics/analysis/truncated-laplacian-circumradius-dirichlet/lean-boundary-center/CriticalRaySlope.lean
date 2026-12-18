import Supergradient
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
theorem sine_ray_any_length {Ω : Set V} (ho : IsOpen Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω μ u) {x e : V} (he : ‖e‖ = 1)
    {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hm : k^2 < μ) (hπ : k*b < Real.pi)
    (hsegment : ∀ t ∈ Icc 0 b, x+t • e ∈ Ω) :
    ∀ t ∈ Icc 0 b, sineChord (u x) (u (x+b • e)) k b t ≤ u (x+t • e) := by
  let A := u x
  let B := u (x+b • e)
  let w := sineChord A B k b
  have hx : x ∈ Ω := by simpa using hsegment 0 ⟨le_rfl,hb.le⟩
  have hA : 0 < A := hpos _ hx
  have hB : 0 < B := hpos _ (hsegment _ ⟨hb.le,le_rfl⟩)
  have hden := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hb) hπ
  have hW : ContDiff ℝ 2 w := by
    unfold w sineChord
    exact ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).div_const _
  have hW' : deriv w = sineChordDeriv A B k b := by
    funext t
    exact (sineChord_hasDeriv A B k b t).deriv
  have hW2 : Differentiable ℝ (deriv w) := by
    rw [hW']
    exact fun t => (sineChordDeriv_hasDeriv A B k b t).differentiableAt
  have hp (t) (ht : t ∈ Icc 0 b) := sineChord_pos hA hB hk hb hπ t ht
  have h0 : w 0 = A := by simp [w,sineChord,hden.ne']
  have hb' : w b = B := by simp [w,sineChord,hden.ne']
  have hstr (t) (ht : t ∈ Ioo 0 b) : 0 < deriv (deriv w) t + μ * w t := by
    rw [hW', (sineChordDeriv_hasDeriv A B k b t).deriv]
    change 0 < -k^2 * w t + μ * w t
    nlinarith [mul_pos (sub_pos.mpr hm) (hp t (Ioo_subset_Icc_self ht))]
  exact axial_comparison ho hμ hu hpos hv he hb hsegment (w:=w) hW
    (hW.differentiable (by decide)) hW2 hp (by rw [h0]; simp [A]) (by rw [hb']) hstr

theorem ray_support_slope {Ω : Set V} (ho : IsOpen Ω) {k ell : ℝ} (hk : 0 < k)
    (heℓ : 0 < ell) (hπ : k*ell < Real.pi)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω (k^2) u) {x e : V} (he : ‖e‖ = 1)
    (hsegment : ∀ t ∈ Ico 0 ell, x+t • e ∈ Ω)
    {g : StrongDual ℝ V} (hg : ∀ y ∈ Ω, u y ≤ u x + g (y-x)) :
    -u x * k * (Real.cos (k*ell)/Real.sin (k*ell)) ≤ g e := by
  have hh (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
      -u x*(s*k)*(Real.cos ((s*k)*(s*ell))/Real.sin ((s*k)*(s*ell))) ≤ g e := by
    let b := s*ell
    let j := s*k
    have hb : 0 < b := mul_pos hs heℓ
    have hj : 0 < j := mul_pos hs hk
    have hbl : b < ell := mul_lt_of_lt_one_left heℓ hs1
    have hjk : j < k := mul_lt_of_lt_one_left hk hs1
    have hjs : j^2 < k^2 := by nlinarith
    have hπ' : j*b < Real.pi := (mul_lt_mul_of_pos_right hjk hb).trans
      ((mul_lt_mul_of_pos_left hbl hk).trans hπ)
    have hbseg (t) (ht : t ∈ Icc 0 b) := hsegment t ⟨ht.1,ht.2.trans_lt hbl⟩
    have H := sine_ray_any_length ho (sq_nonneg k) hu hpos hv he hb hj hjs hπ' hbseg
    let A := u x
    let B := u (x+b • e)
    let w := sineChord A B j b
    have hd := Real.sin_pos_of_pos_of_lt_pi (mul_pos hj hb) hπ'
    have h0 : w 0 = A := by simp [w,sineChord,hd.ne']
    have hj0 := sineChord_hasDeriv A B j b 0
    have htb : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
    have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (w (0+t)-w 0) ≤ g e := by
      filter_upwards [htb,self_mem_nhdsWithin] with t ht ht0
      have H' := (H t ⟨(show 0<t from ht0).le,ht.le⟩).trans (hg _ (hbseg t ⟨ht0.le,ht.le⟩))
      rw [add_sub_cancel_left,map_smul,smul_eq_mul] at H'
      rw [zero_add,h0,smul_eq_mul]
      have H'' : w t - A ≤ t*g e := by dsimp [w,A,B]; linarith
      calc
        t⁻¹ * (w t-A) ≤ t⁻¹ *(t*g e) := mul_le_mul_of_nonneg_left H'' (inv_nonneg.mpr ht0.le)
        _ = g e := by field_simp [(show 0<t from ht0).ne']
    have H'' := le_of_tendsto hj0.tendsto_slope_zero_right hev
    have HB : 0 < B := hpos _ (hbseg b ⟨hb.le,le_rfl⟩)
    change -A*j*(Real.cos (j*b)/Real.sin (j*b)) ≤ g e
    unfold sineChordDeriv at H''
    simp only [mul_zero,sub_zero,Real.cos_zero,mul_one] at H''
    calc
      -A*j*(Real.cos (j*b)/Real.sin (j*b)) ≤
          (-A*j*Real.cos (j*b)+B*j) / Real.sin (j*b) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg HB.le hj.le]) hd.le
      _ ≤ g e := H''
  let F : ℝ → ℝ := fun s => -u x*(s*k)*(Real.cos ((s*k)*(s*ell))/Real.sin ((s*k)*(s*ell)))
  have hcont : ContinuousAt F 1 := by
    unfold F
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk heℓ) hπ).ne'
  have hev : ∀ᶠ s in 𝓝[<] (1:ℝ), F s ≤ g e := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      self_mem_nhdsWithin] with s hs hs1
    exact hh s hs hs1
  simpa [F] using le_of_tendsto hcont.continuousWithinAt hev
end
end TruncatedCircumradius
