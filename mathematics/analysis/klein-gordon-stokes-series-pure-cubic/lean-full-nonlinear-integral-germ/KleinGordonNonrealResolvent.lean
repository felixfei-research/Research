import KleinGordonGermSectors
import Mathlib.Topology.MetricSpace.Lipschitz

open scoped ENNReal NNReal
open Finset
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Nonreal spectral separation with an exact robust coefficient. The estimate
is uniform in the spectral parameter lam≥0, including the central lam=0 case. -/
theorem nonreal_quadratic_separation (z : ℂ) (lam : ℝ) (hlam : 0≤lam) :
    |z.im| *(‖z‖^2+lam) ≤ ‖z‖*‖z^2-(lam:ℂ)‖ := by
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (by positivity)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,mul_pow,sq_abs,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,pow_two,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,Complex.mul_re,Complex.mul_im]
  have he : (z.re*z.re+z.im*z.im)*((z.re*z.re-z.im*z.im-lam)*(z.re*z.re-z.im*z.im-lam)+(z.re*z.im+z.im*z.re)*(z.re*z.im+z.im*z.re))-
    z.im*z.im*((z.re*z.re+z.im*z.im+lam)*(z.re*z.re+z.im*z.im+lam)) = z.re^2*(z.re^2+z.im^2-lam)^2 := by ring
  nlinarith [mul_nonneg (sq_nonneg z.re) (sq_nonneg (z.re^2+z.im^2-lam))]

theorem ray_quadratic_separation (p : ℂ) (t lam : ℝ) (ht : 0<t) (hlam : 0≤lam) (hp : p≠0) :
    (|p.im| /‖p‖)*(‖p*(t:ℂ)‖^2+lam) ≤ ‖(p*(t:ℂ))^2-(lam:ℂ)‖ := by
  have hh := nonreal_quadratic_separation (p*(t:ℂ)) lam hlam
  have him : (p*(t:ℂ)).im=p.im*t := by simp [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  have hn : ‖p*(t:ℂ)‖=‖p‖*t := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  rw [him,abs_mul,abs_of_pos ht,hn] at hh
  have hpn := norm_pos_iff.mpr hp
  -- cancel the positive ray parameter after the squared-norm factor
  have h' : |p.im| *((‖p‖*t)^2+lam) ≤ ‖p‖*‖(p*(t:ℂ))^2-(lam:ℂ)‖ := by
    apply (mul_le_mul_iff_right₀ ht).mp
    linear_combination hh
  rw [hn]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hpn).mpr
  simpa [mul_comm] using h'

/-- Real spectral parameter for every odd Fourier mode is nonnegative. -/
theorem odd_mode_lambda_nonneg (n : ℤ) (hn : n%2=1) : 0≤(n:ℝ)^2-1 := by
  have hcases : n≤ -1 ∨ 1≤n := by omega
  rcases hcases with hl|hr
  · have hh : (n:ℝ)≤ -1 := by exact_mod_cast hl
    nlinarith [sq_nonneg ((n:ℝ)+1)]
  · have hh : 1≤(n:ℝ) := by exact_mod_cast hr
    nlinarith [sq_nonneg ((n:ℝ)-1)]

noncomputable def rayInverseMultiplier (z : ℂ) (n : ℤ) : ℂ :=
  if n%2=1 then (z^2-((n:ℂ)^2-1))⁻¹ else 0

theorem rayInverseMultiplier_bound (p : ℂ) (t t0 : ℝ) (h0 : 0<t0) (ht : t0≤t)
    (hp : p.im≠0) (n : ℤ) :
    ‖rayInverseMultiplier (p*(t:ℂ)) n‖ ≤ 1/(|p.im| *‖p‖*t0^2) := by
  have hp0 : p≠0 := by intro h;apply hp;simp [h]
  have hpn := norm_pos_iff.mpr hp0
  have him := abs_pos.mpr hp
  have htp : 0<t := h0.trans_le ht
  have hb : 0 < |p.im| *‖p‖*t0^2 := by positivity
  unfold rayInverseMultiplier
  split_ifs with hn
  · have hlam := odd_mode_lambda_nonneg n hn
    have hd := ray_quadratic_separation p t ((n:ℝ)^2-1) htp hlam hp0
    have he : (((n:ℝ)^2-1):ℂ)=(n:ℂ)^2-1 := by push_cast;rfl
    push_cast at hd
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos htp] at hd
    have hsq : t0^2≤t^2 := by exact (sq_le_sq₀ h0.le htp.le).mpr ht
    have hpre : |p.im| *‖p‖*t0^2≤ |p.im| /‖p‖*((‖p‖*t)^2+((n:ℝ)^2-1)) := by
      have h1 : |p.im| *‖p‖*t0^2≤|p.im| *‖p‖*t^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      refine h1.trans ?_
      calc
        _ = (|p.im| /‖p‖)*(‖p‖*t)^2 := by field_simp [hpn.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlam) (by positivity)
    have hden := hpre.trans hd
    rw [norm_inv,←one_div]
    exact one_div_le_one_div_of_le hb hden
  · rw [norm_zero]
    positivity

theorem rayInverseMultiplier_exact (p : ℂ) (t : ℝ) (ht : 0<t) (hp : p.im≠0) (n : ℤ) (hn : n%2=1) :
    ((p*(t:ℂ))^2-((n:ℂ)^2-1))*rayInverseMultiplier (p*(t:ℂ)) n=1 := by
  unfold rayInverseMultiplier
  rw [if_pos hn]
  have hp0 : p≠0 := by intro h;apply hp;simp [h]
  have hpn := norm_pos_iff.mpr hp0
  have hlam := odd_mode_lambda_nonneg n hn
  have hd := ray_quadratic_separation p t ((n:ℝ)^2-1) ht hlam hp0
  have he : (((n:ℝ)^2-1):ℂ)=(n:ℂ)^2-1 := by push_cast;rfl
  push_cast at hd
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hd
  have hdpos : 0<(|p.im| /‖p‖)*((‖p‖*t)^2+((n:ℝ)^2-1)) := by positivity
  exact mul_inv_cancel₀ (norm_pos_iff.mp (hdpos.trans_le hd))

/-- An actual bounded diagonal multiplier on the complete Wiener space. -/
noncomputable def wienerDiagonal (a : ℤ→ℂ) (C : ℝ) (_hC : 0≤C) (ha : ∀ n,‖a n‖≤C) (p : Wiener) : Wiener :=
  ⟨fun n=>a n*p n,by
    apply (memℓp_gen_iff (p:=(1:ℝ≥0∞)) (by simp)).mpr
    simp only [ENNReal.toReal_one,Real.rpow_one]
    exact ((wiener_summable p).mul_left C).of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _))⟩

theorem wienerDiagonal_apply (a : ℤ→ℂ) (C : ℝ) (hC : 0≤C) (ha : ∀ n,‖a n‖≤C) (p : Wiener) (n : ℤ) :
    wienerDiagonal a C hC ha p n=a n*p n := rfl

theorem wienerDiagonal_norm_bound (a : ℤ→ℂ) (C : ℝ) (hC : 0≤C) (ha : ∀ n,‖a n‖≤C) (p : Wiener) :
    ‖wienerDiagonal a C hC ha p‖≤C*‖p‖ := by
  rw [wiener_norm_eq,wiener_norm_eq,←tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro n
    rw [wienerDiagonal_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
  · exact wiener_summable _
  · exact (wiener_summable p).mul_left C

noncomputable def wienerDiagonalCLM (a : ℤ→ℂ) (C : ℝ) (hC : 0≤C) (ha : ∀ n,‖a n‖≤C) : Wiener →L[ℂ] Wiener :=
  LinearMap.mkContinuous
    {toFun := wienerDiagonal a C hC ha
     map_add' := fun p q=>by
       ext n
       change a n*(p n+q n)=a n*p n+a n*q n
       ring
     map_smul' := fun z p=>by
       ext n
       change a n*(z*p n)=z*(a n*p n)
       ring} C (wienerDiagonal_norm_bound a C hC ha)

noncomputable def rayInverseCLM (p : ℂ) (t t0 : ℝ) (h0 : 0<t0) (ht : t0≤t) (hp : p.im≠0) : Wiener →L[ℂ] Wiener :=
  wienerDiagonalCLM (rayInverseMultiplier (p*(t:ℂ))) (1/(|p.im| * ‖p‖*t0^2)) (by positivity) (rayInverseMultiplier_bound p t t0 h0 ht hp)

theorem rayInverseCLM_apply (p : ℂ) (t t0 : ℝ) (h0 : 0<t0) (ht : t0≤t) (hp : p.im≠0) (v : Wiener) (n : ℤ) :
    rayInverseCLM p t t0 h0 ht hp v n=rayInverseMultiplier (p*(t:ℂ)) n*v n := rfl

theorem rayInverseCLM_opNorm (p : ℂ) (t t0 : ℝ) (h0 : 0<t0) (ht : t0≤t) (hp : p.im≠0) :
    ‖rayInverseCLM p t t0 h0 ht hp‖≤1/(|p.im| * ‖p‖*t0^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact wienerDiagonal_norm_bound (rayInverseMultiplier (p*(t:ℂ))) _ (by positivity) (rayInverseMultiplier_bound p t t0 h0 ht hp) v

theorem rayInverseCLM_exact (p : ℂ) (t t0 : ℝ) (h0 : 0<t0) (ht : t0≤t) (hp : p.im≠0) (v : Wiener) (n : ℤ) (hn : n%2=1) :
    ((p*(t:ℂ))^2-((n:ℂ)^2-1))*(rayInverseCLM p t t0 h0 ht hp v n)=v n := by
  rw [rayInverseCLM_apply,←mul_assoc,rayInverseMultiplier_exact p t (h0.trans_le ht) hp n hn,one_mul]

noncomputable def rayBound (p : ℂ) (a : ℝ) : ℝ := 1/(|p.im| * ‖p‖*a^2)

theorem rayInverseMultiplier_diff (p : ℂ) (a s t : ℝ) (ha : 0<a) (hs : a≤s) (ht : a≤t) (hp : p.im≠0) (n : ℤ) :
    ‖rayInverseMultiplier (p*(s:ℂ)) n-rayInverseMultiplier (p*(t:ℂ)) n‖ ≤
      rayBound p a ^ 2 * ‖(p*(s:ℂ))^2-(p*(t:ℂ))^2‖ := by
  have hb : 0≤rayBound p a := by unfold rayBound; positivity
  by_cases hn : n%2=1
  · let x := (p*(s:ℂ))^2-((n:ℂ)^2-1)
    let y := (p*(t:ℂ))^2-((n:ℂ)^2-1)
    have hx : x≠0 := by
      intro h
      have hh := rayInverseMultiplier_exact p s (ha.trans_le hs) hp n hn
      change x*rayInverseMultiplier (p*(s:ℂ)) n=1 at hh
      rw [h,zero_mul] at hh
      norm_num at hh
    have hy : y≠0 := by
      intro h
      have hh := rayInverseMultiplier_exact p t (ha.trans_le ht) hp n hn
      change y*rayInverseMultiplier (p*(t:ℂ)) n=1 at hh
      rw [h,zero_mul] at hh
      norm_num at hh
    have hxs : rayInverseMultiplier (p*(s:ℂ)) n=x⁻¹ := by simp [rayInverseMultiplier,hn,x]
    have hyt : rayInverseMultiplier (p*(t:ℂ)) n=y⁻¹ := by simp [rayInverseMultiplier,hn,y]
    have hsub : x⁻¹-y⁻¹=x⁻¹*(y-x)*y⁻¹ := by field_simp
    rw [hxs,hyt,hsub,norm_mul,norm_mul]
    have hxy : ‖y-x‖=‖(p*(s:ℂ))^2-(p*(t:ℂ))^2‖ := by
      dsimp [x,y]
      rw [show (p*(t:ℂ))^2-((n:ℂ)^2-1)-((p*(s:ℂ))^2-((n:ℂ)^2-1))=-((p*(s:ℂ))^2-(p*(t:ℂ))^2) by ring,norm_neg]
    rw [hxy]
    have hxs' : ‖x⁻¹‖≤rayBound p a := by rw [←hxs];exact rayInverseMultiplier_bound p s a ha hs hp n
    have hyt' : ‖y⁻¹‖≤rayBound p a := by rw [←hyt];exact rayInverseMultiplier_bound p t a ha ht hp n
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hxs' (norm_nonneg _)) hyt' (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · simp [rayInverseMultiplier,hn]
    positivity

theorem rayInverseCLM_diff (p : ℂ) (a s t : ℝ) (ha : 0<a) (hs : a≤s) (ht : a≤t) (hp : p.im≠0) :
    ‖rayInverseCLM p s a ha hs hp-rayInverseCLM p t a ha ht hp‖ ≤
      rayBound p a ^ 2 * ‖(p*(s:ℂ))^2-(p*(t:ℂ))^2‖ := by
  let C := rayBound p a ^ 2 * ‖(p*(s:ℂ))^2-(p*(t:ℂ))^2‖
  have hC : 0≤C := by dsimp [C];positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have he : (rayInverseCLM p s a ha hs hp-rayInverseCLM p t a ha ht hp) v =
    wienerDiagonal (fun n=>rayInverseMultiplier (p*(s:ℂ)) n-rayInverseMultiplier (p*(t:ℂ)) n) C hC (rayInverseMultiplier_diff p a s t ha hs ht hp) v := by
    ext n
    rw [ContinuousLinearMap.sub_apply,wienerDiagonal_apply]
    change (rayInverseCLM p s a ha hs hp v) n-(rayInverseCLM p t a ha ht hp v) n=_
    rw [rayInverseCLM_apply,rayInverseCLM_apply,sub_mul]
  rw [he]
  exact wienerDiagonal_norm_bound _ C hC _ v

/-- The actual ray inverse is locally operator-norm Lipschitz on every compact
segment where the real ray parameter is bounded below by a positive constant. -/
theorem rayInverse_continuous (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : p.im≠0) :
    Continuous (fun t : Set.Icc a b=>rayInverseCLM p t a ha t.2.1 hp) := by
  let C : ℝ≥0 := ⟨rayBound p a^2 * (‖p‖^2*(2*b)),by have hb : 0<b := ha.trans_le hab; positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K:=C) (fun s t=>?_)).continuous
  rw [dist_eq_norm]
  have hh := rayInverseCLM_diff p a s t ha s.2.1 t.2.1 hp
  refine hh.trans ?_
  have hst : 0≤(s:ℝ)+(t:ℝ) := by linarith [s.2.1,t.2.1]
  have hd : ‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖ = ‖p‖^2*(|(s:ℝ)-(t:ℝ)| *((s:ℝ)+(t:ℝ))) := by
    rw [show (p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2=p^2*(((s:ℝ)-(t:ℝ):ℝ):ℂ)*(((s:ℝ)+(t:ℝ):ℝ):ℂ) by push_cast;ring]
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hst]
    ring
  rw [hd]
  change _≤(C:ℝ)*dist (s:ℝ) (t:ℝ)
  rw [Real.dist_eq]
  change _≤rayBound p a^2*(‖p‖^2*(2*b))* |(s:ℝ)-(t:ℝ)|
  have he : (s:ℝ)+(t:ℝ)≤2*b := by linarith [s.2.2,t.2.2]
  have h := mul_le_mul_of_nonneg_left he (show 0≤rayBound p a^2*‖p‖^2* |(s:ℝ)-(t:ℝ)| by positivity)
  nlinarith only [h]

end KGActual

#print axioms KGActual.ray_quadratic_separation
#print axioms KGActual.rayInverseMultiplier_bound
#print axioms KGActual.rayInverseMultiplier_exact

#print axioms KGActual.rayInverseCLM_opNorm
#print axioms KGActual.rayInverseCLM_exact

#print axioms KGActual.rayInverseCLM_diff
#print axioms KGActual.rayInverse_continuous
