import AxialCompare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def sineChord (A B k b t : ℝ) : ℝ :=
  (A * Real.sin (k*(b-t)) + B * Real.sin (k*t)) / Real.sin (k*b)

def sineChordDeriv (A B k b t : ℝ) : ℝ :=
  (-A*k * Real.cos (k*(b-t)) + B*k * Real.cos (k*t)) / Real.sin (k*b)

theorem sineChord_hasDeriv (A B k b t : ℝ) :
    HasDerivAt (sineChord A B k b) (sineChordDeriv A B k b t) t := by
  have d1 := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul k
  have d2 := (hasDerivAt_id t).const_mul k
  unfold sineChord sineChordDeriv
  convert (((d1.sin.const_mul A).add (d2.sin.const_mul B)).div_const (Real.sin (k*b))) using 1 <;> simp <;> ring

theorem sineChordDeriv_hasDeriv (A B k b t : ℝ) :
    HasDerivAt (sineChordDeriv A B k b) (-k^2 * sineChord A B k b t) t := by
  have d1 := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul k
  have d2 := (hasDerivAt_id t).const_mul k
  unfold sineChord sineChordDeriv
  convert (((d1.cos.const_mul (-A*k)).add (d2.cos.const_mul (B*k))).div_const (Real.sin (k*b))) using 1 <;> simp <;> ring

theorem sineChord_pos {A B k b : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : 0 < k)
    (hb : 0 < b) (hπ : k*b < Real.pi) (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < sineChord A B k b t := by
  unfold sineChord
  have hden := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hb) hπ
  have h1 : k*(b-t) < Real.pi := lt_of_le_of_lt (by nlinarith [mul_nonneg hk.le ht.1]) hπ
  have h2 : k*t < Real.pi := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hk.le) hπ
  apply div_pos _ hden
  by_cases hz : t = 0
  · subst t
    simp only [sub_zero,mul_zero,Real.sin_zero,add_zero]
    exact mul_pos hA hden
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hA.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hk.le (sub_nonneg.mpr ht.2)) h1.le))
      (mul_pos hB (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk (lt_of_le_of_ne ht.1 (Ne.symm hz))) h2))

theorem ray_sine_comparison {Ω : Set V} (ho : IsOpen Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω μ u) {x e : V} (he : ‖e‖ = 1)
    {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hm : k^2 < μ)
    (ha : Real.pi/2 < k*b) (hπ : k*b < Real.pi)
    (hsegment : ∀ t ∈ Icc 0 b, x+t • e ∈ Ω) {B : ℝ} (hB : 0 < B)
    (hBend : B ≤ u (x+b • e)) :
    ∀ t ∈ Icc 0 b, sineChord (u x) B k b t ≤ u (x+t • e) := by
  let A := u x
  let w := sineChord A B k b
  have hx : x ∈ Ω := by simpa using hsegment 0 ⟨le_rfl,hb.le⟩
  have hA : 0 < A := hpos _ hx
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
    (hW.differentiable (by decide)) hW2 hp (by rw [h0]; simp [A]) (by rw [hb']; exact hBend) hstr

theorem sine_chord_strict_right {A B k b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hb : 0 < b) (hk : 0 < k) (ha : Real.pi/2 < k*b) (hπ : k*b < Real.pi) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), A < sineChord A B k b t := by
  let w := sineChord A B k b
  have hden := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hb) hπ
  have h0 : w 0 = A := by simp [w,sineChord,hden.ne']
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt ha (by linarith [Real.pi_pos])
  have hd0 : 0 < sineChordDeriv A B k b 0 := by
    apply div_pos _ hden
    simp only [sub_zero,mul_zero,Real.cos_zero,mul_one]
    have hgood : 0 < (-A*k) * Real.cos (k*b) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hA) hk) hcos
    exact add_pos hgood (mul_pos hB hk)
  have hev := (sineChord_hasDeriv A B k b 0).tendsto_slope_zero_right.eventually
    (lt_mem_nhds hd0)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  have htp : 0 < t := ht0
  have ht' : 0 < t⁻¹ * (w t - w 0) := by simpa [w] using ht
  have hx : 0 < w t - w 0 := by
    by_contra! H
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htp.le) H)) ht'
  rw [h0] at hx
  exact sub_pos.mp hx

theorem ray_increases_from_center {Ω : Set V} (ho : IsOpen Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω μ u) {x e : V} (he : ‖e‖ = 1)
    {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hm : k^2 < μ)
    (ha : Real.pi/2 < k*b) (hπ : k*b < Real.pi)
    (hsegment : ∀ t ∈ Icc 0 b, x+t • e ∈ Ω) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u x < u (x+t • e) := by
  have hx : x ∈ Ω := by simpa using hsegment 0 ⟨le_rfl,hb.le⟩
  have hB := hpos _ (hsegment _ ⟨hb.le,le_rfl⟩)
  have H := ray_sine_comparison ho hμ hu hpos hv he hb hk hm ha hπ hsegment hB le_rfl
  have htb : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
  filter_upwards [sine_chord_strict_right (hpos _ hx) hB hb hk ha hπ,htb,self_mem_nhdsWithin]
    with t ht htb ht0
  exact ht.trans_le (H _ ⟨(show 0 < t from ht0).le,htb.le⟩)
end
end TruncatedCircumradius
