import KleinGordonDiskEquation

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
theorem actual_extended_nonreal_integral_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p.im≠0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    (∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
      (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1) ∧
    (Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖)) ∧
    ∀ n : ℤ,(p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let f := canonicalGermRay c C q hc3 hC hq hc p
  have hp0 : p≠0 := by intro h;apply hp;simp [h]
  obtain ⟨hfc,hfo,hcont,_,hfs,hfe⟩ := canonicalGermRay_spec c C q hc3 hC hq hc p hp
  have hmatch : ∀ t∈Icc 0 1, f t=p • U ((t:ℂ)*p) :=
    by
      intro t ht
      change canonicalGermRay c C q hc3 hC hq hc p t=p • U ((t:ℂ)*p)
      rw [complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp t ht.1]
      congr 1
      by_cases hz : t=0
      · subst t;simp [U,diskExtendedBorel,complexBorelContinuation,diskRayGood]
      · have hn : (((t:ℂ)*p):ℂ).im≠0 := by
          rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
          exact mul_ne_zero hz hp
        exact (diskExtendedBorel_nonreal c C q hc3 hC hq hc _ hn).symm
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



/-- The common continuation through the first resonance disk satisfies the
complete nonlinear Borel equation throughout its entire pole-free domain
(except the removable normalization point zero, where the germ applies). -/
theorem actual_germ_disk_and_nonreal_Borel_equation (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ U : ℂ→Wiener,AnalyticOnNhd ℂ U {z : ℂ | z.im≠0 ∨ ‖z‖^2<8} ∧
      U =ᶠ[nhds 0] (actualWienerSeries c).sum ∧
      ∀ p : ℂ,p≠0 → (p.im≠0 ∨ ‖p‖^2<8) →
        (∀ j : ℕ,IntervalIntegrable (fun s : ℝ=>p • wienerConvolution (U ((s:ℂ)*p))
          (analyticBorelFold U j (((1-s:ℝ):ℂ)*p))) volume 0 1) ∧
        (Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖)) ∧
        ∀ n : ℤ,(p^2-((n:ℂ)^2-1))*U p n=nonlinearAnalyticSource c U p n := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨V,hV,hgerm,hmatch⟩ := actual_germ_holomorphic_first_resonance_disk c C q hc3 hC hq hc
  have he := diskExtendedBorel_germ_overlap c C q hc3 hC hq hc
  refine ⟨U,?_,he,?_⟩
  · intro p hp
    rcases hp with hn|hd
    · have h := complexBorelContinuation_analyticAt c C q hc3 hC hq hc p hn
      apply h.congr
      have ev : ∀ᶠ z in nhds p,z.im≠0 := Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn)
      exact ev.mono (fun z hz=>(diskExtendedBorel_nonreal c C q hc3 hC hq hc z hz).symm)
    · by_cases hp0 : p=0
      · subst p
        obtain ⟨_,hr,hg⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
        exact (hg.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)).congr he.symm
      · exact diskExtendedBorel_analyticAt_nonzero_disk c C q hc3 hC hq hc p ⟨hp0,by simpa using hd⟩
  · intro p hp hd
    rcases hd with hn|hd
    · exact actual_extended_nonreal_integral_equation c C q hc3 hC hq hc p hn
    · exact actual_disk_integral_equation c C q hc3 hC hq hc p ⟨hp,by simpa using hd⟩

end KGActual
#print axioms KGActual.actual_germ_disk_and_nonreal_Borel_equation
