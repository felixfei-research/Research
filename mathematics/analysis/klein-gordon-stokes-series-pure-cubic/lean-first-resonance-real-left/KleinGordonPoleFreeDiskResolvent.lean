import KleinGordonComplexDomainEquation

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

def diskRayGood (b : ℝ) (p : ℂ) : Prop := p≠0 ∧ ‖p‖^2*b^2<8
noncomputable def diskRayBound (p : ℂ) (a b : ℝ) : ℝ :=
  max (1/(‖p‖^2*a^2)) (1/(8-‖p‖^2*b^2))

theorem diskRayBound_nonneg (p : ℂ) (a b : ℝ) : 0≤diskRayBound p a b :=
  (by positivity : 0≤1/(‖p‖^2*a^2)).trans (le_max_left _ _)

theorem diskRayGood_eventually (b : ℝ) (p : ℂ) (hp : diskRayGood b p) :
    ∀ᶠ q in nhds p,diskRayGood b q := by
  have h : ContinuousAt (fun q : ℂ=>‖q‖^2*b^2) p := by fun_prop
  have hne : ∀ᶠ q : ℂ in nhds p,q≠0 := isOpen_ne.mem_nhds hp.1
  exact hne.and (h.preimage_mem_nhds (isOpen_Iio.mem_nhds hp.2))

theorem odd_lambda_gap (n : ℤ) (hn : n%2=1) :
    (n:ℝ)^2-1=0 ∨ 8≤(n:ℝ)^2-1 := by
  rcases (show n=-1 ∨ n=1 ∨ n≤ -3 ∨ 3≤n by omega) with rfl|rfl|hl|hr
  · left;norm_num
  · left;norm_num
  · right;have h : (n:ℝ)≤ -3 := by exact_mod_cast hl
    nlinarith [sq_nonneg ((n:ℝ)+3)]
  · right;have h : (3:ℝ)≤n := by exact_mod_cast hr
    nlinarith [sq_nonneg ((n:ℝ)-3)]

theorem disk_ray_denominator_lower (p : ℂ) (a b t : ℝ) (ha : 0<a)
    (ht : t∈Icc a b) (hp : diskRayGood b p) (n : ℤ) (hn : n%2=1) :
    if (n:ℝ)^2-1=0 then ‖p‖^2*a^2≤‖(p*(t:ℂ))^2-((n:ℂ)^2-1)‖
      else 8-‖p‖^2*b^2≤‖(p*(t:ℂ))^2-((n:ℂ)^2-1)‖ := by
  have ht0 : 0<t := ha.trans_le ht.1
  have hb0 : 0<b := ht0.trans_le ht.2
  have hz : ‖(p*(t:ℂ))^2‖=‖p‖^2*t^2 := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,mul_pow]
  split_ifs with h
  · have he : (n:ℂ)^2-1=0 := by exact_mod_cast h
    rw [he,sub_zero,hz]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le ht0.le).2 ht.1) (by positivity)
  · have hg : 8≤(n:ℝ)^2-1 := (odd_lambda_gap n hn).resolve_left h
    have he : ((n:ℝ)^2-1 : ℝ) = ‖(n:ℂ)^2-1‖ := by
      rw [show (n:ℂ)^2-1=(((n:ℝ)^2-1:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(n:ℝ)^2-1)]
    have hd := norm_sub_norm_le ((n:ℂ)^2-1) ((p*(t:ℂ))^2)
    rw [←he,hz,norm_sub_rev] at hd
    have hb := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ht0.le hb0.le).2 ht.2) (show 0≤‖p‖^2 by positivity)
    linarith

theorem disk_ray_inverse_bound (p : ℂ) (a b t : ℝ) (ha : 0<a)
    (ht : t∈Icc a b) (hp : diskRayGood b p) (n : ℤ) :
    ‖rayInverseMultiplier (p*(t:ℂ)) n‖≤diskRayBound p a b := by
  have h1 : 0<‖p‖^2*a^2 := by have := norm_pos_iff.mpr hp.1;positivity
  have h2 : 0<8-‖p‖^2*b^2 := sub_pos.mpr hp.2
  unfold rayInverseMultiplier
  split_ifs with hn
  · rw [norm_inv,←one_div]
    have hd := disk_ray_denominator_lower p a b t ha ht hp n hn
    split_ifs at hd with h
    · exact (one_div_le_one_div_of_le h1 hd).trans (le_max_left _ _)
    · exact (one_div_le_one_div_of_le h2 hd).trans (le_max_right _ _)
  · rw [norm_zero];exact diskRayBound_nonneg p a b

theorem disk_ray_inverse_exact (p : ℂ) (a b t : ℝ) (ha : 0<a)
    (ht : t∈Icc a b) (hp : diskRayGood b p) (n : ℤ) (hn : n%2=1) :
    ((p*(t:ℂ))^2-((n:ℂ)^2-1))*rayInverseMultiplier (p*(t:ℂ)) n=1 := by
  have h1 : 0<‖p‖^2*a^2 := by have := norm_pos_iff.mpr hp.1;positivity
  have h2 : 0<8-‖p‖^2*b^2 := sub_pos.mpr hp.2
  have hd := disk_ray_denominator_lower p a b t ha ht hp n hn
  have hpos : 0<‖(p*(t:ℂ))^2-((n:ℂ)^2-1)‖ := by split_ifs at hd <;> exact (by first | exact h1.trans_le hd | exact h2.trans_le hd)
  rw [rayInverseMultiplier,if_pos hn,mul_inv_cancel₀ (norm_pos_iff.mp hpos)]

noncomputable def diskRayInverseCLM (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b)
    (hp : diskRayGood b p) : Wiener→L[ℂ] Wiener :=
  wienerDiagonalCLM (rayInverseMultiplier (p*((t:ℝ):ℂ))) (diskRayBound p a b)
    (diskRayBound_nonneg p a b) (disk_ray_inverse_bound p a b t ha t.2 hp)

theorem diskRayInverseCLM_apply (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b)
    (hp : diskRayGood b p) (v : Wiener) (n : ℤ) :
    diskRayInverseCLM p a b ha t hp v n=rayInverseMultiplier (p*((t:ℝ):ℂ)) n*v n := rfl

theorem diskRayInverseCLM_opNorm (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b) (hp : diskRayGood b p) :
    ‖diskRayInverseCLM p a b ha t hp‖≤diskRayBound p a b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (diskRayBound_nonneg p a b)
  exact wienerDiagonal_norm_bound _ _ (diskRayBound_nonneg p a b) (disk_ray_inverse_bound p a b t ha t.2 hp)

theorem diskRayInverseCLM_exact (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b)
    (hp : diskRayGood b p) (v : Wiener) (n : ℤ) (hn : n%2=1) :
    ((p*((t:ℝ):ℂ))^2-((n:ℂ)^2-1))*(diskRayInverseCLM p a b ha t hp v n)=v n := by
  rw [diskRayInverseCLM_apply,←mul_assoc,disk_ray_inverse_exact p a b t ha t.2 hp n hn,one_mul]

theorem diskRayInverseCLM_even_zero (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b)
    (hp : diskRayGood b p) (v : Wiener) (n : ℤ) (hn : n%2≠1) :
    diskRayInverseCLM p a b ha t hp v n=0 := by simp [diskRayInverseCLM_apply,rayInverseMultiplier,hn]

theorem diskRayInverseCLM_nonreal (p : ℂ) (a b : ℝ) (ha : 0<a) (t : Icc a b)
    (hp : diskRayGood b p) (hnr : p.im≠0) :
    diskRayInverseCLM p a b ha t hp = rayInverseCLM p t a ha t.2.1 hnr := by
  ext v n
  exact (diskRayInverseCLM_apply p a b ha t hp v n).trans (rayInverseCLM_apply p t a ha t.2.1 hnr v n).symm

theorem diskRayMultiplier_diff (p : ℂ) (a b : ℝ) (s t : Icc a b) (ha : 0<a) (hp : diskRayGood b p) (n : ℤ) :
    ‖rayInverseMultiplier (p*((s:ℝ):ℂ)) n-rayInverseMultiplier (p*((t:ℝ):ℂ)) n‖ ≤
      diskRayBound p a b ^ 2 * ‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖ := by
  have hb : 0≤diskRayBound p a b := diskRayBound_nonneg p a b
  by_cases hn : n%2=1
  · let x := (p*((s:ℝ):ℂ))^2-((n:ℂ)^2-1)
    let y := (p*((t:ℝ):ℂ))^2-((n:ℂ)^2-1)
    have hx : x≠0 := by
      intro h
      have hh := disk_ray_inverse_exact p a b s ha s.2 hp n hn
      change x*rayInverseMultiplier (p*((s:ℝ):ℂ)) n=1 at hh
      rw [h,zero_mul] at hh
      norm_num at hh
    have hy : y≠0 := by
      intro h
      have hh := disk_ray_inverse_exact p a b t ha t.2 hp n hn
      change y*rayInverseMultiplier (p*((t:ℝ):ℂ)) n=1 at hh
      rw [h,zero_mul] at hh
      norm_num at hh
    have hxs : rayInverseMultiplier (p*((s:ℝ):ℂ)) n=x⁻¹ := by simp [rayInverseMultiplier,hn,x]
    have hyt : rayInverseMultiplier (p*((t:ℝ):ℂ)) n=y⁻¹ := by simp [rayInverseMultiplier,hn,y]
    have hsub : x⁻¹-y⁻¹=x⁻¹*(y-x)*y⁻¹ := by field_simp
    rw [hxs,hyt,hsub,norm_mul,norm_mul]
    have hxy : ‖y-x‖=‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖ := by
      dsimp [x,y]
      rw [show (p*((t:ℝ):ℂ))^2-((n:ℂ)^2-1)-((p*((s:ℝ):ℂ))^2-((n:ℂ)^2-1))=-((p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2) by ring,norm_neg]
    rw [hxy]
    have hxs' : ‖x⁻¹‖≤diskRayBound p a b := by rw [←hxs];exact disk_ray_inverse_bound p a b s ha s.2 hp n
    have hyt' : ‖y⁻¹‖≤diskRayBound p a b := by rw [←hyt];exact disk_ray_inverse_bound p a b t ha t.2 hp n
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hxs' (norm_nonneg _)) hyt' (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · simp [rayInverseMultiplier,hn]
    positivity

theorem diskRayInverseCLM_diff (p : ℂ) (a b : ℝ) (s t : Icc a b) (ha : 0<a) (hp : diskRayGood b p) :
    ‖diskRayInverseCLM p a b ha s hp-diskRayInverseCLM p a b ha t hp‖ ≤
      diskRayBound p a b ^ 2 * ‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖ := by
  let C := diskRayBound p a b ^ 2 * ‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖
  have hC : 0≤C := by dsimp [C];positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have he : (diskRayInverseCLM p a b ha s hp-diskRayInverseCLM p a b ha t hp) v =
    wienerDiagonal (fun n=>rayInverseMultiplier (p*((s:ℝ):ℂ)) n-rayInverseMultiplier (p*((t:ℝ):ℂ)) n) C hC (diskRayMultiplier_diff p a b s t ha hp) v := by
    ext n
    rw [ContinuousLinearMap.sub_apply,wienerDiagonal_apply]
    change (diskRayInverseCLM p a b ha s hp v) n-(diskRayInverseCLM p a b ha t hp v) n=_
    rw [diskRayInverseCLM_apply,diskRayInverseCLM_apply,sub_mul]
  rw [he]
  exact wienerDiagonal_norm_bound _ C hC _ v

/-- The actual ray inverse is locally operator-norm Lipschitz on every compact
segment where the real ray parameter is bounded below by a positive constant. -/
theorem diskRayInverse_continuous (p : ℂ) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hp : diskRayGood b p) :
    Continuous (fun t : Set.Icc a b=>diskRayInverseCLM p a b ha t hp) := by
  let C : ℝ≥0 := ⟨diskRayBound p a b^2 * (‖p‖^2*(2*b)),by have hb : 0<b := ha.trans_le hab; positivity⟩
  apply (LipschitzWith.of_dist_le_mul (K:=C) (fun s t=>?_)).continuous
  rw [dist_eq_norm]
  have hh := diskRayInverseCLM_diff p a b s t ha hp
  refine hh.trans ?_
  have hst : 0≤(s:ℝ)+(t:ℝ) := by linarith [s.2.1,t.2.1]
  have hd : ‖(p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2‖ = ‖p‖^2*(|(s:ℝ)-(t:ℝ)| *((s:ℝ)+(t:ℝ))) := by
    rw [show (p*((s:ℝ):ℂ))^2-(p*((t:ℝ):ℂ))^2=p^2*(((s:ℝ)-(t:ℝ):ℝ):ℂ)*(((s:ℝ)+(t:ℝ):ℝ):ℂ) by push_cast;ring]
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hst]
    ring
  rw [hd]
  change _≤(C:ℝ)*dist (s:ℝ) (t:ℝ)
  rw [Real.dist_eq]
  change _≤diskRayBound p a b^2*(‖p‖^2*(2*b))* |(s:ℝ)-(t:ℝ)|
  have he : (s:ℝ)+(t:ℝ)≤2*b := by linarith [s.2.2,t.2.2]
  have h := mul_le_mul_of_nonneg_left he (show 0≤diskRayBound p a b^2*‖p‖^2* |(s:ℝ)-(t:ℝ)| by positivity)
  nlinarith only [h]

end KGActual
#print axioms KGActual.disk_ray_denominator_lower
#print axioms KGActual.diskRayInverseCLM_exact

#print axioms KGActual.diskRayInverse_continuous
