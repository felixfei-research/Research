import KleinGordonComplexContinuation

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- The holomorphic nonreal-domain field agrees with the normalized germ
on an entire neighborhood of the origin, not merely at one radius or on
separately chosen rays. -/
theorem complexBorelContinuation_germ_overlap (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    complexBorelContinuation c C q hc3 hC hq hc =ᶠ[nhds 0] (actualWienerSeries c).sum := by
  obtain ⟨a,ha,_,hSeed⟩ := actual_transverse_seed c C q hc3 hC hq hc 0
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hodd : ∀ n,¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  let P : ℂ→ℂ := fun z=>((1/a:ℝ):ℂ)*z
  have hP : Tendsto P (nhds 0) (nhds 0) := by
    have h : ContinuousAt P 0 := continuousAt_const.mul continuousAt_id
    simpa [P] using h.tendsto
  have hev := hP.eventually hSeed
  filter_upwards [hev] with z hz
  by_cases hz0 : z.im≠0
  · let p := P z
    have hp : p.im≠0 := by
      change (((1/a:ℝ):ℂ)*z).im≠0
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero (by positivity) hz0
    have hp0 : p≠0 := by intro h;apply hp;simp [h]
    have hpa : (a:ℂ)*p=z := by
      change (a:ℂ)*(((1/a:ℝ):ℂ)*z)=z
      push_cast
      field_simp [show (a:ℂ)≠0 by exact_mod_cast ha.ne']
    obtain ⟨hState,hgerm⟩ := hz
    let u := analyticSeedHistory c a p
    let g := segmentCutoff a ha.le u
    let Q := max L ‖u‖
    have hQ : 1≤Q := hL.trans (le_max_left _ _)
    have hLQ : L≤Q := le_max_left _ _
    have huQ : ‖u‖≤Q := le_max_right _ _
    have hcQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
    obtain ⟨f,hfc,hfo,hfg,hcont,hfs,hfe⟩ := actual_global_real_ray_of_seed d p hp a ha g hState Q hQ
      (fun s _=>(segmentCutoff_bound a ha.le u s).trans huQ) hcQ hodd
    have hf : ActualGermRay c p f :=
      ⟨hfc,hfo,hcont,⟨a,ha,fun s hs=>(hfg s hs.2).trans ((segmentCutoff_val a ha.le u ⟨s,hs⟩).trans (hgerm ⟨s,hs⟩))⟩,hfs,hfe⟩
    have hEq := actual_germ_ray_unique c C q hq hc p hp f (canonicalGermRay c C q hc3 hC hq hc p) hf (canonicalGermRay_spec c C q hc3 hC hq hc p hp)
    have he := complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp a ha.le
    rw [hpa,←hEq,hfg a le_rfl,show g a=u ⟨a,ha.le,le_rfl⟩ from segmentCutoff_val a ha.le u ⟨a,ha.le,le_rfl⟩,hgerm ⟨a,ha.le,le_rfl⟩,hpa] at he
    have h := congrArg (fun w : Wiener=>p⁻¹ • w) he.symm
    change p⁻¹ • (p • complexBorelContinuation c C q hc3 hC hq hc z) = p⁻¹ • (p • (actualWienerSeries c).sum z) at h
    simpa only [smul_smul,inv_mul_cancel₀ hp0,one_smul] using h
  · simp [complexBorelContinuation,hz0]

/-- The common holomorphic complex field solves the complete original
complex straight-segment Bochner equation at every nonreal z; all the
actual fold integrands are integrable and the full nonlinear series
converges absolutely. -/
theorem actual_complex_domain_integral_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0) :
    let U := complexBorelContinuation c C q hc3 hC hq hc
    (∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
      (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1) ∧
    (Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖)) ∧
    ∀ n : ℤ,(p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  let U := complexBorelContinuation c C q hc3 hC hq hc
  let f := canonicalGermRay c C q hc3 hC hq hc p
  have hp0 : p≠0 := by intro h;apply hp;simp [h]
  obtain ⟨hfc,hfo,hcont,_,hfs,hfe⟩ := canonicalGermRay_spec c C q hc3 hC hq hc p hp
  have hmatch : ∀ t∈Icc 0 1, f t=p • U ((t:ℂ)*p) :=
    fun t ht=>complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp t ht.1
  have hfold : ∀ (j:ℕ) (t:ℝ), t∈Icc 0 1 → rayFold f j t=p • analyticBorelFold U j ((t:ℂ)*p) :=
    fun j t ht=>actual_rayFold_matches_complex U p f 1 hfc hmatch j t ht
  have hint : ∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
      (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1 := by
    intro j
    have hi := (global_rayFold_integrand_integrable f hfc hcont 1 j).intervalIntegrable (a:=0) (b:=1)
    have his := hi.smul p⁻¹
    apply IntervalIntegrable.congr _ his
    intro s hs
    have hsm : s∈Icc 0 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hs)
    have hts : 1-s∈Icc 0 1 := ⟨by linarith [hsm.2],by linarith [hsm.1]⟩
    change p⁻¹ • wienerConvolution (f s) (rayFold f j (1-s))=_
    rw [hmatch s hsm,hfold j (1-s) hts,wienerConvolution_smul_left,wienerConvolution_smul_right,smul_smul,smul_smul,inv_mul_cancel₀ hp0,one_mul]
  let A : ℕ→Wiener := fun j=>if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0
  have hfold1 : ∀ n,rayFold f (n+3) 1=p • analyticBorelFold U (n+3) p := by
    intro n
    simpa only [Complex.ofReal_one,one_mul] using hfold (n+3) 1 ⟨zero_le_one,le_rfl⟩
  have hterm : ∀ n,shiftedOddCoefficient c n • rayFold f (n+3) 1=p • A (n+3) := by
    intro n
    by_cases hn : Odd (n+3)
    · simp only [shiftedOddCoefficient,if_pos hn,A,show 3≤n+3 by omega,true_and]
      rw [hfold1,smul_smul,smul_smul,mul_comm]
    · simp [shiftedOddCoefficient,A,hn]
  have hs : Summable (fun j=>‖A j‖) := by
    apply (summable_nat_add_iff 3).1
    apply ((hfs 1 zero_le_one).mul_left ‖p‖⁻¹).congr
    intro n
    rw [hterm,norm_smul,←mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0),one_mul]
  have hsource := actual_ray_source_matches_complex c U p f 1 hfc hmatch 1 ⟨zero_le_one,le_rfl⟩
    (by simpa only [Complex.ofReal_one,one_mul] using hs)
  have hsource' : rayNonlinear (shiftedOddCoefficient c) f 1=p • nonlinearAnalyticSource c U p := by
    simpa only [Complex.ofReal_one,one_mul] using hsource
  have hf1 : f 1=p • U p := by simpa only [Complex.ofReal_one,one_mul] using hmatch 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨hint,hs,?_⟩
  intro n
  have he := hfe 1 zero_le_one n
  change ((p*(1:ℂ))^2-((n:ℂ)^2-1))*f 1 n=rayNonlinear (shiftedOddCoefficient c) f 1 n at he
  rw [mul_one,hf1,hsource',lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply] at he
  change (p^2-((n:ℂ)^2-1))*(p*U p n)=p*nonlinearAnalyticSource c U p n at he
  apply mul_left_cancel₀ hp0
  linear_combination he

/-- One genuine complex-domain holomorphic continuation of the normalized
Klein–Gordon Borel germ, on both nonreal half-planes, with an open-neighborhood
overlap at zero. Every nonreal point satisfies the original full nonlinear
straight-segment Bochner equation with integrable folds and norm summability.
No assertion about boundary limits at a resonance or the Stokes jump. -/
theorem actual_germ_holomorphic_complex_continuation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ U : ℂ→Wiener,
      AnalyticOnNhd ℂ U {z : ℂ | z.im≠0} ∧
      U =ᶠ[nhds 0] (actualWienerSeries c).sum ∧ AnalyticAt ℂ U 0 ∧
      ∀ p : ℂ,p.im≠0 →
        (∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
          (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1) ∧
        (Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖)) ∧
        ∀ n : ℤ,(p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  let U := complexBorelContinuation c C q hc3 hC hq hc
  have hover := complexBorelContinuation_germ_overlap c C q hc3 hC hq hc
  obtain ⟨_,hr,hgerm⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
  have hg : AnalyticAt ℂ (actualWienerSeries c).sum 0 :=
    hgerm.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)
  exact ⟨U,fun z hz=>complexBorelContinuation_analyticAt c C q hc3 hC hq hc z hz,hover,
    hg.congr hover.symm,fun z hz=>actual_complex_domain_integral_equation c C q hc3 hC hq hc z hz⟩

end KGActual
#print axioms KGActual.complexBorelContinuation_germ_overlap
#print axioms KGActual.actual_complex_domain_integral_equation

#print axioms KGActual.actual_germ_holomorphic_complex_continuation
