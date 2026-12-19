import WavePhysicalScale
open BCCCloud MeasureTheory Set Filter
open scoped Topology
namespace CriticalWave

noncomputable def variationalShape (ell q u : ℝ) := ell*u^3-q*u^4/2
noncomputable def shapeMax (ell q : ℝ) := 27*ell^4/(32*q^3)

theorem exact_profile_shape_max {ell q u : ℝ} (he : 0<ell) (hq : 0<q) (hu : 0≤u) :
    variationalShape ell q u≤shapeMax ell q := by
  let x := 3*ell/(2*q)
  have hx : 0<x := div_pos (by positivity) (by positivity)
  have heq : shapeMax ell q - variationalShape ell q u =
      q/6*(u-x)^2*(3*u^2+2*u*x+x^2) := by
    unfold shapeMax variationalShape
    dsimp [x]
    field_simp
    ring
  rw [← sub_nonneg,heq]
  positivity

theorem exact_shape_at_scaled_test {ell q : ℝ} (hq : 0<q) :
    variationalShape ell q (3*ell/(2*q))=shapeMax ell q := by
  unfold variationalShape shapeMax
  field_simp
  ring

theorem exact_above_threshold_cost {ell q theta p t M : ℝ}
    (he : 0<ell) (hq : 0<q) (hθ : 0<theta) (hp : 1<p) (hM : 0<M)
    (ht : Real.sqrt 2/(theta*(p-1)*Real.sqrt M)<t)
    (hShape : 2/(t*theta*(p-1))^2<shapeMax ell q) :
    t*Real.sqrt (q/3) > (4*q/(3*Real.sqrt theta*ell))^2/(2*(p-1)) := by
  have hp1 : 0<p-1 := by linarith
  have ht₀ : 0<t := (div_pos (by positivity) (by positivity)).trans ht
  let s := 4*q/(3*Real.sqrt theta*ell)
  have hθroot : 0<Real.sqrt theta := Real.sqrt_pos.2 hθ
  have hs : 0<s := by dsimp [s]; positivity
  have hcs : 0<2*(p-1) := by linarith
  have heq : (s^2/(2*(p-1)))^2 =
      (q/3)*(2/(theta*(p-1))^2)/(shapeMax ell q) := by
    unfold s shapeMax
    have hθ' : Real.sqrt theta^2=theta := Real.sq_sqrt hθ.le
    have hR : 0<Real.sqrt theta := Real.sqrt_pos.2 hθ
    field_simp [he.ne',hq.ne',hθ.ne',hR.ne',show p-1≠0 by linarith]
    rw [show Real.sqrt theta^4=(Real.sqrt theta^2)^2 by ring,hθ']
    ring
  have hsh : 0<shapeMax ell q := by unfold shapeMax; positivity
  have hA : 2/(theta*(p-1))^2<t^2*shapeMax ell q := by
    have hh := (div_lt_iff₀ (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero ht₀.ne' hθ.ne') (by linarith)))).1 hShape
    rw [mul_pow,mul_pow] at hh
    refine (div_lt_iff₀ (sq_pos_of_ne_zero (mul_ne_zero hθ.ne' (by linarith)))).2 ?_
    nlinarith only [hh]
  have hAsq : (s^2/(2*(p-1)))^2<(t*Real.sqrt (q/3))^2 := by
    rw [heq,show (t*Real.sqrt (q/3))^2=t^2*(q/3) by rw [mul_pow,Real.sq_sqrt (div_nonneg hq.le (by norm_num))],div_lt_iff₀ hsh]
    nlinarith only [mul_lt_mul_of_pos_left hA (show 0<q/3 by positivity)]
  change s^2/(2*(p-1)) < t*Real.sqrt (q/3)
  by_contra! hn
  have hn2 := pow_le_pow_left₀ (show 0≤t*Real.sqrt (q/3) by positivity) hn 2
  exact (not_lt_of_ge hn2) hAsq

theorem normalized_test_rate_opens {p theta t M ell q : ℝ}
    (he : 0<ell) (hq : 0<q) (htheta : 0<theta) (hp : 1<p) (hM : 0<M)
    (ht : Real.sqrt 2/(theta*(p-1)*Real.sqrt M)<t)
    (hShape : 2/(t*theta*(p-1))^2<shapeMax ell q) :
    ∃ lam : ℝ,0<lam ∧ lam<q/3 ∧
      (4*q/(3*Real.sqrt theta*ell))^2/(2*(p-1))<t*Real.sqrt lam := by
  let c := (4*q/(3*Real.sqrt theta*ell))^2/(2*(p-1))
  have hp1 : 0<p-1 := by linarith
  have ht₀ : 0<t := (div_pos (by positivity) (by positivity)).trans ht
  have hc : 0≤c := div_nonneg (sq_nonneg _) (by linarith)
  have h := exact_above_threshold_cost he hq htheta hp hM ht hShape
  have hr : c/t<Real.sqrt (q/3) := (div_lt_iff₀ ht₀).2 (by linarith [h])
  let r := (c/t+Real.sqrt (q/3))/2
  have hR : 0<r := half_pos (add_pos_of_nonneg_of_pos (div_nonneg hc ht₀.le) (Real.sqrt_pos.2 (div_pos hq (by norm_num))))
  have hr2 : r<Real.sqrt (q/3) := by dsimp [r]; linarith
  refine ⟨r^2,sq_pos_of_pos hR,?_,?_⟩
  · have hv := pow_lt_pow_left₀ hr2 hR.le (by norm_num : 2≠0)
    rwa [Real.sq_sqrt (by positivity)] at hv
  · rw [Real.sqrt_sq hR.le]
    have hr3 : c/t<r := by dsimp [r]; linarith
    exact (div_lt_iff₀ ht₀).1 hr3 |>.trans_eq (by ring)

end CriticalWave
