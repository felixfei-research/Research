import KleinGordonActualLaplaceEquation

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000

noncomputable def rayChord (p q : ℂ) (t : ℝ) : ℂ := (1-(t:ℂ))*p+(t:ℂ)*q

theorem rayChord_norm_im_re (p q z : ℂ) (η : ℝ) (hη : 0<η)
    (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hs : (η≤p.im ∧ η≤q.im) ∨ (p.im≤ -η ∧ q.im≤ -η))
    (t : ℝ) (ht : t∈Icc 0 1) :
    ‖rayChord p q t‖≤1 ∧ η≤|(rayChord p q t).im| ∧
      min (z*p).re (z*q).re≤(z*rayChord p q t).re := by
  let w := rayChord p q t
  have h1 : 0≤1-t := sub_nonneg.mpr ht.2
  constructor
  · unfold rayChord
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h1,abs_of_nonneg ht.1,hp,hq,mul_one,mul_one]
    linarith
  have him : w.im=(1-t)*p.im+t*q.im := by
    unfold w rayChord
    simp [Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  constructor
  · rcases hs with h|h
    · have hl : η≤w.im := by
        rw [him]
        nlinarith [mul_nonneg h1 (sub_nonneg.mpr h.1),mul_nonneg ht.1 (sub_nonneg.mpr h.2)]
      exact hl.trans (le_abs_self _)
    · have hl : w.im≤ -η := by
        rw [him]
        nlinarith [mul_nonneg h1 (sub_nonneg.mpr h.1),mul_nonneg ht.1 (sub_nonneg.mpr h.2)]
      exact (show η≤ -w.im by linarith).trans (neg_le_abs _)
  · have hRe : (z*w).re=(1-t)*(z*p).re+t*(z*q).re := by
      unfold w rayChord
      rw [show z*((1-(t:ℂ))*p+(t:ℂ)*q)=(1-(t:ℂ))*(z*p)+(t:ℂ)*(z*q) by ring]
      simp [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    rw [hRe]
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr (min_le_left (z*p).re (z*q).re)),
      mul_nonneg ht.1 (sub_nonneg.mpr (min_le_right (z*p).re (z*q).re))]

/-- The true infinite directional Borel transforms glue across any overlapping
inward half-planes for two fixed directions in the same nonreal half-plane.
The finite chord is entirely in the actual holomorphic nonreal domain and
its normalized directions retain the angular margin. The chord at infinity
and both omitted tails vanish. -/
theorem actual_borel_laplace_same_bank_glue (c : ℕ→ℂ) (C q0 : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq0 : 0≤q0) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q0^j) (η : ℝ) (hη : 0<η) :
    let U := diskExtendedBorel c C q0 hc3 hC hq0 hc
    ∃ N : ℝ,0<N ∧ ∀ p q z : ℂ,‖p‖=1→‖q‖=1→
      ((η≤p.im ∧ η≤q.im) ∨ (p.im≤ -η ∧ q.im≤ -η))→
      N<min (z*p).re (z*q).re →
      actualBorelLaplaceRay U p z=actualBorelLaplaceRay U q z := by
  let U := diskExtendedBorel c C q0 hc3 hC hq0 hc
  obtain ⟨B,ν,hB,hν,hgrowth⟩ := actual_sector_exponential_growth c C q0 hc3 hC hq0 hc η hη
  obtain ⟨B',ν',hB',hν',htail⟩ := actual_borel_laplace_tail c C q0 hc3 hC hq0 hc η hη
  let N := max ν ν'
  refine ⟨N,hν.trans_le (le_max_left _ _),?_⟩
  intro p q z hp hq hs hz
  let a := min (z*p).re (z*q).re-ν
  have ha : 0<a := sub_pos.mpr ((le_max_left ν ν').trans_lt hz)
  have hp0 : η≤|p.im| := by rcases hs with h|h;exact h.1.trans (le_abs_self _);exact (show η≤ -p.im by linarith).trans (neg_le_abs _)
  have hqAngle : η≤|q.im| := by rcases hs with h|h;exact h.2.trans (le_abs_self _);exact (show η≤ -q.im by linarith).trans (neg_le_abs _)
  have hpim : p.im≠0 := by intro h;rw [h,abs_zero] at hp0;linarith
  have hqim : q.im≠0 := by intro h;rw [h,abs_zero] at hqAngle;linarith
  have hz' : ν'<min (z*p).re (z*q).re := (le_max_right ν ν').trans_lt hz
  obtain ⟨hiP,hTP⟩ := htail p z hp hp0 (hz'.trans_le (min_le_left _ _))
  obtain ⟨hiQ,hTQ⟩ := htail q z hq hqAngle (hz'.trans_le (min_le_right _ _))
  let P := truncatedBorelLaplace U z
  let F := fun w=>Complex.exp (-z*w) • U w
  have chordBound (T : ℝ) (hT : 0<T) : ‖P ((T:ℂ)*q)-P ((T:ℂ)*p)‖≤2*T*B*Real.exp (-a*T) := by
    let b : ℂ := (T:ℂ)*(q-p)
    let w : ℝ→ℂ := fun t=>(T:ℂ)*p+(t:ℂ)*b
    have hwEq (t : ℝ) : w t=(T:ℂ)*rayChord p q t := by unfold w b rayChord;ring
    have hdom (t : ℝ) (ht : t∈Icc 0 1) : w t∈FirstOpenDomain := by
      left
      have hgeo := (rayChord_norm_im_re p q z η hη hp hq hs t ht).2.1
      have hI : (rayChord p q t).im≠0 := by intro h;rw [h,abs_zero] at hgeo;linarith
      rw [hwEq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero hT.ne' hI
    have hD (t : ℝ) (ht : t∈uIcc 0 1) : HasDerivAt P (F (w t)) (w t) :=
      actual_borel_laplace_primitive c C q0 hc3 hC hq0 hc z (w t) (hdom t (by simpa [uIcc_of_le zero_le_one] using ht))
    have hC0 : ContinuousOn (fun t=>F (w t)) (uIcc 0 1) := by
      intro t ht
      have hA := (diskExtendedBorel_analyticAt_domain c C q0 hc3 hC hq0 hc _ (hdom t (by simpa [uIcc_of_le zero_le_one] using ht))).continuousAt
      have hcont : Continuous w := by unfold w;fun_prop
      exact ((Complex.continuous_exp.comp (continuous_const.mul hcont)).continuousAt.smul
        (ContinuousAt.comp (f:=w) (g:=U) hA hcont.continuousAt)).continuousWithinAt
    have hI := affine_path_primitive_integral P F ((T:ℂ)*p) b 0 1 hD hC0
    have he0 : (T:ℂ)*p+((0:ℝ):ℂ)*b=(T:ℂ)*p := by simp
    have he1 : (T:ℂ)*p+((1:ℝ):ℂ)*b=(T:ℂ)*q := by unfold b;push_cast;ring
    rw [he0,he1] at hI
    rw [←hI]
    have hnormb : ‖b‖≤2*T := by
      unfold b
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
      have h := norm_sub_le q p
      rw [hp,hq] at h
      nlinarith [mul_le_mul_of_nonneg_left h hT.le]
    have hpoint (t : ℝ) (ht : t∈Icc 0 1) : ‖b • F (w t)‖≤2*T*B*Real.exp (-a*T) := by
      obtain ⟨hW,hI,hR⟩ := rayChord_norm_im_re p q z η hη hp hq hs t ht
      let v := rayChord p q t
      have hvpos : 0<‖v‖ := hη.trans_le (hI.trans (Complex.abs_im_le_norm v))
      have hv0 : (‖v‖:ℂ)≠0 := by exact_mod_cast hvpos.ne'
      let e : ℂ := (‖v‖:ℂ)⁻¹*v
      have he : ‖e‖=1 := by unfold e;rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hvpos,inv_mul_cancel₀ hvpos.ne']
      have heI : η≤|e.im| := by
        unfold e
        rw [←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,abs_mul,abs_inv,abs_of_pos hvpos]
        rw [←div_eq_inv_mul]
        apply (le_div_iff₀ hvpos).2
        exact (mul_le_of_le_one_right hη.le hW).trans hI
      have hwe : w t=((T*‖v‖:ℝ):ℂ)*e := by
        rw [hwEq]
        unfold e v
        push_cast
        change (T:ℂ)*v=(T:ℂ)*(‖v‖:ℂ)*((‖v‖:ℂ)⁻¹*v)
        field_simp [hv0] <;> ring
      have hU := (hgrowth e he heI (T*‖v‖) (mul_pos hT hvpos)).1
      rw [←hwe] at hU
      have hU' : ‖U (w t)‖≤B*Real.exp (ν*T) := hU.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_left hW (mul_nonneg hν.le hT.le)
        nlinarith)) hB.le)
      have hRe : (z*w t).re≥T*min (z*p).re (z*q).re := by
        rw [hwEq,show z*((T:ℂ)*rayChord p q t)=(T:ℂ)*(z*rayChord p q t) by ring,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        exact mul_le_mul_of_nonneg_left hR hT.le
      unfold F
      rw [norm_smul,norm_smul,Complex.norm_exp,neg_mul,Complex.neg_re]
      calc
        _ ≤ (2*T)*(Real.exp (-(T*min (z*p).re (z*q).re))*(B*Real.exp (ν*T))) :=
          mul_le_mul hnormb (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hU' (norm_nonneg _) (Real.exp_nonneg _)) (by positivity) (by positivity)
        _ = _ := by
          rw [show (2*T)*(Real.exp (-(T*min (z*p).re (z*q).re))*(B*Real.exp (ν*T)))=
            2*T*B*(Real.exp (-(T*min (z*p).re (z*q).re))*Real.exp (ν*T)) by ring,←Real.exp_add]
          congr 2
          unfold a;ring
    have hBnd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (f:=fun t=>b • F (w t)) (C:=2*T*B*Real.exp (-a*T)) (fun t ht=>hpoint t (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at ht)))
    simpa using hBnd
  let Ep : ℝ→ℝ := fun T=>B'*Real.exp (-((z*p).re-ν')*T)/((z*p).re-ν')
  let Eq : ℝ→ℝ := fun T=>B'*Real.exp (-((z*q).re-ν')*T)/((z*q).re-ν')
  let E : ℝ→ℝ := fun T=>2*T*B*Real.exp (-a*T)+Ep T+Eq T
  have hExp (d : ℝ) (hd : 0<d) : Tendsto (fun T : ℝ=>Real.exp (-d*T)) atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hEp : Tendsto Ep atTop (nhds 0) := by
    unfold Ep
    simpa using ((hExp ((z*p).re-ν') (sub_pos.mpr (hz'.trans_le (min_le_left _ _)))).const_mul B').div_const ((z*p).re-ν')
  have hEq : Tendsto Eq atTop (nhds 0) := by
    unfold Eq
    simpa using ((hExp ((z*q).re-ν') (sub_pos.mpr (hz'.trans_le (min_le_right _ _)))).const_mul B').div_const ((z*q).re-ν')
  have ht0 : Tendsto (fun T:ℝ=>T*Real.exp (-a*T)) atTop (nhds 0) := by
    simpa [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have hE : Tendsto E atTop (nhds 0) := by
    have h := ht0.const_mul (2*B)
    have he : (fun T : ℝ=>2*T*B*Real.exp (-a*T))=(fun T=>2*B*(T*Real.exp (-a*T))) := by funext T;ring
    convert (h.add hEp).add hEq using 1
    · funext T
      unfold E
      ring
    · simp
  have hAll : ∀ᶠ T : ℝ in atTop,‖actualBorelLaplaceRay U q z-actualBorelLaplaceRay U p z‖≤E T := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [actual_laplace_truncation_plus_tail c C q0 hc3 hC hq0 hc p z hpim T hT hiP,
      actual_laplace_truncation_plus_tail c C q0 hc3 hC hq0 hc q z hqim T hT hiQ]
    let Tp := ∫ t in Ioi T,rayLaplaceIntegrand U p z t
    let Tq := ∫ t in Ioi T,rayLaplaceIntegrand U q z t
    have he : (P ((T:ℂ)*q)+Tq)-(P ((T:ℂ)*p)+Tp)=(P ((T:ℂ)*q)-P ((T:ℂ)*p))+Tq-Tp := by abel
    change ‖(P ((T:ℂ)*q)+Tq)-(P ((T:ℂ)*p)+Tp)‖≤E T
    rw [he]
    have h1 := norm_sub_le ((P ((T:ℂ)*q)-P ((T:ℂ)*p))+Tq) Tp
    have h2 := norm_add_le (P ((T:ℂ)*q)-P ((T:ℂ)*p)) Tq
    have h3 := chordBound T hT
    have h4 := hTP T hT.le
    have h5 := hTQ T hT.le
    change ‖Tp‖≤Ep T at h4
    change ‖Tq‖≤Eq T at h5
    unfold E
    linarith
  have hzNorm : ‖actualBorelLaplaceRay U q z-actualBorelLaplaceRay U p z‖≤0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hE hAll
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hzNorm)).symm

end KGActual
#print axioms KGActual.actual_borel_laplace_same_bank_glue
