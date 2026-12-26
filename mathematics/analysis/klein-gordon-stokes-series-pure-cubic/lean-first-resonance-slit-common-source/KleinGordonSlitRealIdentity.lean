import KleinGordonLogPathIdentity

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2500000

/-- Pullback of the exact physical Volterra source equation on the real
part of the logarithmic slit chart. Every term uses the actual physical
field and kernel; the identity follows by real changes of variable. -/
theorem actual_slit_log_identity_real (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : ℝ) (hR : 0<R) (hR1 : R<1/2) (x : ℝ) (hx : x<Real.log R) :
    nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) (resonancePoint (x:ℂ))=
      slitKnownForcing c C q hc3 hC hq hc R (resonancePoint (x:ℂ))+
      logSlitVolterraIntegral c C q hc3 hC hq hc R (x:ℂ) := by
  let μ := firstOddResonance
  let pr := μ-Real.exp x
  let p : ℂ := (pr:ℂ)
  let x0r := μ-R/2
  let x0 : ℂ := (x0r:ℂ)
  let w0r := Real.log (R/2)
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let H := physicalCutoffForcing c C q hc3 hC hq hc (3/4)
  let g : ℝ→Wiener := fun s=>wienerConvolution (U (s:ℂ)) (K ((pr-s:ℝ):ℂ))
  have hμ := firstOddResonance_range
  have hexp : Real.exp x<R := by rw [←Real.exp_log hR];exact Real.exp_lt_exp.mpr hx
  have hpr0 : 0<pr := by dsimp [pr];linarith [hμ.1]
  have hprμ : pr<μ := by dsimp [pr];linarith [Real.exp_pos x]
  have hx00 : 0<x0r := by dsimp [x0r];linarith [hμ.1]
  have hx0μ : x0r<μ := by dsimp [x0r];linarith
  have hap : 0≤(3/4:ℝ)*pr := by positivity
  have hapμ : (3/4:ℝ)*pr<μ := by linarith
  have hres : resonancePoint (x:ℂ)=p := by
    rw [resonancePoint,←Complex.ofReal_exp];dsimp [p,pr,μ];push_cast;rfl
  have hgc : ContinuousOn g (Ico 0 μ) := actual_real_path_integrand_continuous c C q hc3 hC hq hc pr hpr0.le hprμ
  have hsubsets : ∀ (u v : ℝ),0≤u→u<μ→0≤v→v<μ→uIcc u v⊆Ico 0 μ := by
    intro u v hu huμ hv hvμ s hs
    rw [mem_uIcc] at hs
    exact hs.elim (fun h=>⟨hu.trans h.1,h.2.trans_lt hvμ⟩) (fun h=>⟨hv.trans h.1,h.2.trans_lt huμ⟩)
  have hpD : p∈FirstOpenDomain := by right;change ‖(pr:ℂ)‖<μ;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpr0];exact hprμ
  have hp0 : p≠0 := by dsimp [p];exact_mod_cast hpr0.ne'
  have hs := actual_physical_radial_Volterra_split c C q hc3 hC hq hc (3/4) (by norm_num) (by norm_num) p hpD hp0
  have hrad : (∫ t in (3/4:ℝ)..1,p • wienerConvolution (U ((t:ℂ)*p)) (K (((1-t:ℝ):ℂ)*p)))=
      ∫ s in ((3/4:ℝ)*pr)..pr,g s := by
    let f : ℝ→ℝ := fun t=>t*pr
    have hd : ∀ t∈uIcc (3/4:ℝ) 1,HasDerivAt f pr t := fun t _=>by simpa [f] using (hasDerivAt_id t).mul_const pr
    have hm : f '' uIcc (3/4:ℝ) 1⊆Ico 0 μ := by
      intro s hs
      obtain ⟨t,ht,rfl⟩ := hs
      rw [uIcc_of_le (by norm_num : (3/4:ℝ)≤1)] at ht
      exact ⟨mul_nonneg (by linarith [ht.1]) hpr0.le,
        (mul_le_mul_of_nonneg_right ht.2 hpr0.le).trans_lt (by simpa using hprμ)⟩
    have h := intervalIntegral.integral_comp_smul_deriv' (g:=g) hd continuousOn_const (hgc.mono hm)
    change (∫ t in (3/4:ℝ)..1,pr • g (t*pr))=∫ s in (3/4:ℝ)*pr..1*pr,g s at h
    rw [one_mul] at h
    rw [←h]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [g,p]
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    push_cast
    congr 2 <;> ring
  have hB : slitKnownForcing c C q hc3 hC hq hc R p=H p+∫ s in ((3/4:ℝ)*pr)..x0r,g s := by
    unfold slitKnownForcing
    change H p+∫ t : ℝ in 0..1,(resonanceBase R-(3/4:ℂ)*p) •
      wienerConvolution (U (complexSegment ((3/4:ℂ)*p) (resonanceBase R) (t:ℂ)))
        (K (p-complexSegment ((3/4:ℂ)*p) (resonanceBase R) (t:ℂ)))=_
    rw [←real_segment_change g ((3/4:ℝ)*pr) x0r (hgc.mono (hsubsets _ _ hap hapμ hx00.le hx0μ))]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp [g,p,resonanceBase,x0r,μ,complexSegment]
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    push_cast
    rfl
  have hJ : logSlitVolterraIntegral c C q hc3 hC hq hc R (x:ℂ)=∫ s in x0r..pr,g s := by
    let f : ℝ→ℝ := fun t=>μ-Real.exp (w0r+t*(x-w0r))
    let f' : ℝ→ℝ := fun t=> -(x-w0r)*Real.exp (w0r+t*(x-w0r))
    have hf : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt f (f' t) t := by
      intro t _
      have he := (Real.hasDerivAt_exp (w0r+t*(x-w0r))).comp t
        ((hasDerivAt_const t w0r).add ((hasDerivAt_id t).mul_const (x-w0r)))
      exact (hasDerivAt_const t μ).sub he |>.congr_deriv (by dsimp [f'];ring)
    have hf' : ContinuousOn f' (uIcc (0:ℝ) 1) := by unfold f';fun_prop
    have hw0 : w0r<Real.log R := Real.log_lt_log (by positivity) (by linarith)
    have hfimage : f '' uIcc 0 1⊆Ico 0 μ := by
      intro s hs
      obtain ⟨t,ht,rfl⟩ := hs
      rw [uIcc_of_le zero_le_one] at ht
      have hh : w0r+t*(x-w0r)<Real.log R := by
        calc
          _ = (1-t)*w0r+t*x := by ring
          _ ≤ (1-t)*max w0r x+t*max w0r x :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ = max w0r x := by ring
          _ < _ := max_lt hw0 hx
      have he : Real.exp (w0r+t*(x-w0r))<R := by rw [←Real.exp_log hR];exact Real.exp_lt_exp.mpr hh
      exact ⟨by dsimp [f];linarith [hμ.1],by dsimp [f];linarith [Real.exp_pos (w0r+t*(x-w0r))]⟩
    have h := intervalIntegral.integral_comp_smul_deriv' (g:=g) hf hf' (hgc.mono hfimage)
    have h0 : f 0=x0r := by dsimp [f,x0r,w0r];rw [zero_mul,add_zero,Real.exp_log (by positivity)]
    have h1 : f 1=pr := by dsimp [f,pr];rw [one_mul,show w0r+(x-w0r)=x by ring]
    rw [h0,h1] at h
    rw [←h]
    unfold logSlitVolterraIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    change (((x:ℂ)-logBase R)*(-Complex.exp (complexSegment (logBase R) (x:ℂ) (t:ℂ)))) •
      wienerConvolution (U (resonancePoint (complexSegment (logBase R) (x:ℂ) (t:ℂ))))
        (K (resonancePoint (x:ℂ)-resonancePoint (complexSegment (logBase R) (x:ℂ) (t:ℂ)))) = f' t • g (f t)
    have hv : complexSegment (logBase R) (x:ℂ) (t:ℂ)=((w0r+t*(x-w0r):ℝ):ℂ) := by
      unfold complexSegment logBase;dsimp [w0r];push_cast;rfl
    rw [hv,hres,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    have hrv : resonancePoint ((w0r+t*(x-w0r):ℝ):ℂ)=(f t:ℂ) := by
      rw [resonancePoint,←Complex.ofReal_exp]
      dsimp [f,μ];push_cast;rfl
    rw [hrv]
    dsimp [g,p]
    change (((x:ℂ)-logBase R)*(-Complex.exp ((w0r+t*(x-w0r):ℝ):ℂ))) • wienerConvolution (U (f t:ℂ)) (K ((pr:ℂ)-(f t:ℂ))) = ((f' t:ℝ):ℂ) • wienerConvolution (U (f t:ℂ)) (K ((pr-f t:ℝ):ℂ))
    have hscalar : ((x:ℂ)-logBase R)*(-Complex.exp ((w0r+t*(x-w0r):ℝ):ℂ))=(f' t:ℂ) := by
      rw [←Complex.ofReal_exp]
      change ((x:ℂ)-(w0r:ℂ))*(-(Real.exp (w0r+t*(x-w0r)):ℂ))=((-(x-w0r)*Real.exp (w0r+t*(x-w0r)):ℝ):ℂ)
      rw [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub]
      ring
    rw [hscalar]
    exact congrArg (fun z : ℂ => (f' t:ℂ) • wienerConvolution (U (f t:ℂ)) (K z)) (Complex.ofReal_sub pr (f t)).symm
  rw [hres,hB,hJ]
  change nonlinearAnalyticSource c U p=_
  change nonlinearAnalyticSource c U p=H p+∫ t in (3/4:ℝ)..1,p • wienerConvolution (U ((t:ℂ)*p)) (K (((1-t:ℝ):ℂ)*p)) at hs
  rw [hs,hrad]
  have hI1 : IntervalIntegrable g volume ((3/4:ℝ)*pr) x0r := (hgc.mono (hsubsets _ _ hap hapμ hx00.le hx0μ)).intervalIntegrable
  have hI2 : IntervalIntegrable g volume x0r pr := (hgc.mono (hsubsets _ _ hx00.le hx0μ hpr0.le hprμ)).intervalIntegrable
  have hI := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  exact (congrArg (fun v=>H p+v) hI.symm).trans (add_assoc _ _ _).symm

end KGActual
#print axioms KGActual.actual_slit_log_identity_real
