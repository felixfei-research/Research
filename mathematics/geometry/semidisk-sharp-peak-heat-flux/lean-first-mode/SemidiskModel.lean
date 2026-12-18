import SemidiskRoot

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped ContDiff Topology

abbrev Point := ℝ × ℝ
def radius (p : Point) := Real.sqrt (p.1^2+p.2^2)
def domain (R : ℝ) : Set Point := {p | 0 < p.2 ∧ radius p < R}
def mode (k : ℝ) (p : Point) := if radius p = 0 then 0 else j1 (k*radius p)*p.2/radius p

theorem radius_nonneg (p : Point) : 0 ≤ radius p := Real.sqrt_nonneg _
theorem radius_pos_of_y_pos {p : Point} (h : 0 < p.2) : 0 < radius p := by
  apply Real.sqrt_pos.2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos h)

theorem radius_double (p : Point) (a : ℝ) : radius (a*p.1,a*p.2) = |a| * radius p := by
  unfold radius
  change Real.sqrt ((a*p.1)^2+(a*p.2)^2) = _
  rw [show (a*p.1)^2+(a*p.2)^2 = a^2*(p.1^2+p.2^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem mode_positive_of_firstRoot {k j : ℝ} (hk : 0<k)
    (hRoot : ∀ r ∈ Ioo 0 j, 0 < j1 r) (p : Point) (hp : p ∈ domain (j/k)) :
    0 < mode k p := by
  have hR := radius_pos_of_y_pos hp.1
  rw [mode,if_neg hR.ne']
  exact div_pos (mul_pos (hRoot _ ⟨mul_pos hk hR,by
    have K : radius p < j/k := hp.2
    rw [lt_div_iff₀ hk] at K
    linarith only [K,mul_comm k (radius p)]⟩) hp.1) hR

theorem mode_boundary_flat (k x : ℝ) : mode k (x,0) = 0 := by
  unfold mode
  split <;> simp

theorem mode_boundary_arc {k j : ℝ} (hk : 0<k) (hj : j1 j = 0)
    {p : Point} (hp : radius p = j/k) : mode k p = 0 := by
  unfold mode
  split
  · rfl
  · have H : k*radius p = j := by rw [hp]; field_simp
    rw [H,hj,zero_mul,zero_div]

def normFactor (k j : ℝ) := Real.sqrt Real.pi * j * |j0 j| / (2*k)

theorem j0_nonzero_at_firstRoot {j : ℝ} (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ r ∈ Ioo 0 j, 0<j1 r) : j0 j ≠ 0 := by
  have c0 : 0 < j/2 := by positivity
  have c1 : j/2 < j := by linarith
  have H := intervalIntegral.integral_pos (f:= fun r => r*(j1 r)^2) hj
    ((continuous_id.mul (j1_smooth.continuous.pow 2)).continuousOn)
    (fun r hr => mul_nonneg hr.1.le (sq_nonneg _))
    ⟨j/2,⟨c0.le,c1.le⟩,mul_pos c0 (sq_pos_of_pos (hFirst _ ⟨c0,c1⟩))⟩
  rw [j1_norm_at_zero hz] at H
  intro E
  simp [E] at H

theorem normFactor_pos {k j : ℝ} (hk : 0<k) (hj : 0<j) (h : j0 j ≠ 0) :
    0 < normFactor k j := by
  unfold normFactor
  exact div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hj) (abs_pos.mpr h))
    (mul_pos (by norm_num) hk)

/-- Inward unit-normal profile on the semicircle, parametrized by displacement from its boundary point. -/
def arcTrace (k R : ℝ) (p : Point) (t : ℝ) :=
  mode k ((1-t/R)*p.1,(1-t/R)*p.2)

theorem arcTrace_deriv {k R : ℝ} (hR : 0<R) {p : Point} (hp : radius p=R) :
    HasDerivAt (arcTrace k R p) (-k*j1p (k*R)*p.2/R) 0 := by
  have I : HasDerivAt (fun t : ℝ => k*(R-t)) (-k) 0 := by
    simpa only [id_eq,mul_neg,mul_one] using (((hasDerivAt_id (0:ℝ)).const_sub R).const_mul k)
  have O : HasDerivAt j1 (j1p (k*R)) ((fun t : ℝ => k*(R-t)) 0) := by
    simpa only [sub_zero] using j1_hasDeriv (k*R)
  have H := (O.comp 0 I).mul_const (p.2/R)
  have H' : HasDerivAt (fun t => j1 (k*(R-t))*(p.2/R)) (-k*j1p (k*R)*p.2/R) 0 := by
    convert H using 1 <;> ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hR] with t ht
  have u : 0 < 1-t/R := by
    rw [sub_pos,div_lt_iff₀ hR]; exact (by simpa using ht)
  have RR : radius ((1-t/R)*p.1,(1-t/R)*p.2) = (1-t/R)*R :=
    by rw [radius_double,abs_of_pos u,hp]
  unfold arcTrace mode
  rw [RR,if_neg (mul_ne_zero u.ne' hR.ne')]
  have E : (1-t/R)*R = R-t := by field_simp
  rw [show k*(R-t)=k*((1-t/R)*R) by rw [E]]
  field_simp [u.ne',hR.ne',show R-t ≠ 0 by linarith [show t<R from ht]]

#print axioms mode_positive_of_firstRoot
#print axioms arcTrace_deriv

theorem j1_odd (r : ℝ) : j1 (-r) = - j1 r := by
  unfold j1
  simp_rw [neg_mul,Real.sin_neg,neg_mul,intervalIntegral.integral_neg,neg_div]

theorem flat_midpoint_profile (k t : ℝ) : mode k (0,t) = j1 (k*t) := by
  have RR : radius (0,t) = |t| := by simp [radius, Real.sqrt_sq_eq_abs]
  unfold mode
  rw [RR]
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [abs_of_neg h, if_neg (neg_ne_zero.mpr h.ne),mul_neg,j1_odd]
    field_simp [h.ne]
  · simp [j1_zero]
  · rw [abs_of_pos h,if_neg h.ne']
    exact mul_div_cancel_right₀ _ h.ne'

theorem flat_midpoint_deriv (k : ℝ) :
    HasDerivAt (fun t => mode k (0,t)) (k/2) 0 := by
  simp_rw [flat_midpoint_profile]
  have H := (j1_hasDeriv (k*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul k)
  simpa only [mul_zero,id_eq,mul_one, one_mul,j1p_zero,Function.comp_def, one_div, div_eq_mul_inv, mul_comm] using H

theorem flat_trace_deriv (k x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => mode k (x,t)) (j1 (k*|x|)/|x|) 0 := by
  let R (t : ℝ) := radius (x,t)
  have HR0 : R 0 = |x| := by simp [R,radius,Real.sqrt_sq_eq_abs]
  have HR : Continuous R := by
    unfold R radius
    fun_prop
  let g (t : ℝ) := j1 (k*R t)/R t
  have HD : DifferentiableAt ℝ R 0 := by
    unfold R radius
    apply DifferentiableAt.sqrt ((differentiableAt_const (x^2)).add (differentiableAt_id.pow 2))
    exact ne_of_gt (by simpa using sq_pos_of_ne_zero hx)
  have hg : DifferentiableAt ℝ g 0 :=
    ((j1_smooth.differentiable (by simp) _).comp 0 ((differentiableAt_const k).mul HD)).div
      HD (by rw [HR0]; exact abs_ne_zero.mpr hx)
  have H := (hasDerivAt_id (0:ℝ)).mul hg.hasDerivAt
  have htrue : HasDerivAt (fun t => t*g t) (j1 (k*|x|)/|x|) 0 := by
    simpa only [id_eq,one_mul,zero_mul,add_zero,g,HR0] using H
  apply htrue.congr_of_eventuallyEq
  have F : ∀ᶠ t in 𝓝 (0:ℝ), R t ≠ 0 :=
    (isOpen_ne.preimage HR).mem_nhds (by change R 0 ≠ 0; rw [HR0]; exact abs_ne_zero.mpr hx)
  filter_upwards [F] with t ht
  unfold mode
  change (if R t = 0 then _ else _) = _
  rw [if_neg ht]
  unfold g
  ring

theorem raw_peak_flat_le {k : ℝ} (hk : 0<k) (x : ℝ) (hx : x ≠ 0) :
    abs (j1 (k*|x|)/|x|) ≤ k/2 := by
  rw [abs_div, abs_of_nonneg (abs_nonneg _), div_le_iff₀ (abs_pos.mpr hx)]
  exact (j1_abs_le_half_mul (mul_nonneg hk.le (abs_nonneg _))).trans_eq (by ring)

theorem raw_peak_arc_le {k R : ℝ} (hk : 0<k) (hR : 0<R) {p : Point} (hp : radius p=R) :
    |-k*j1p (k*R)*p.2/R| ≤ k/2 := by
  have PY : |p.2| ≤ R := by
    rw [← hp,abs_eq_max_neg]
    apply max_le
    · exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p.1] : p.2^2 ≤ p.1^2+p.2^2)
    · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.1] : (-p.2)^2 ≤ p.1^2+p.2^2)
  rw [abs_div,abs_of_pos hR,div_le_iff₀ hR,abs_mul,abs_mul,abs_neg,abs_of_pos hk]
  have V : k * |j1p (k*R)| ≤ k / 2 := by
    calc k * |j1p (k*R)| ≤ k * (1/2) := mul_le_mul_of_nonneg_left (j1p_abs_le_half _) hk.le
      _ = _ := by ring
  exact mul_le_mul V PY (abs_nonneg _) (by positivity)

#print axioms flat_midpoint_deriv
#print axioms raw_peak_arc_le
