import KleinGordonActualLaplaceTail

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 3000000

noncomputable def resonanceCirclePoint (ρ θ : ℝ) : ℂ :=
  resonancePoint ((Real.log ρ:ℂ)+Complex.I*(θ:ℂ))

noncomputable def normalizedClockwiseArc (U : ℂ→Wiener) (ρ : ℝ) (z θ : ℂ) : Wiener :=
  let p := resonancePoint ((Real.log ρ:ℂ)+Complex.I*θ)
  (-Complex.I) • (Complex.exp (-z*(p-(firstOddResonance:ℂ))) • ((p-(firstOddResonance:ℂ)) • U p))

/-- Constant-residue comparison on an open angular interval. -/
theorem clockwise_arc_integral_error (f : ℝ→Wiener) (R : Wiener) (a : ℝ) (ha : 0≤a)
    (hfc : ContinuousOn f (Ioo (-Real.pi) Real.pi))
    (hpoint : ∀ θ∈Ioo (-Real.pi) Real.pi,‖f θ-(-Complex.I) • R‖≤a) :
    IntegrableOn f (Ioo (-Real.pi) Real.pi) ∧
    ‖(∫ θ in Ioo (-Real.pi) Real.pi,f θ)-((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R‖≤(2*Real.pi)*a := by
  let S := Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := measurableSet_Ioo
  have hSvol : (volume : Measure ℝ) S=ENNReal.ofReal (2*Real.pi) := by
    unfold S
    rw [Real.volume_Ioo,sub_neg_eq_add,←two_mul]
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ,hSvol];exact ENNReal.ofReal_lt_top⟩
  have hgi : Integrable (fun _ : ℝ=>a+‖R‖) (volume.restrict S) := integrable_const _
  have hfint : IntegrableOn f S := by
    apply hgi.mono' (hfc.aestronglyMeasurable hSm)
    filter_upwards [ae_restrict_mem (μ:=volume) hSm] with θ hθ
    have h := norm_sub_norm_le (f θ) ((-Complex.I) • R)
    rw [norm_smul,norm_neg,Complex.norm_I,one_mul] at h
    linarith [hpoint θ hθ]
  have hconst : Integrable (fun _ : ℝ=>(-Complex.I) • R) (volume.restrict S) := integrable_const _
  have hdiff : ‖∫ θ in S,f θ-(-Complex.I) • R‖≤(2*Real.pi)*a := by
    have hbound : ∀ᵐ θ ∂volume.restrict S,‖f θ-(-Complex.I) • R‖≤a := by
      filter_upwards [ae_restrict_mem (μ:=volume) hSm] with θ hθ using hpoint θ hθ
    calc
      _ ≤ ∫ θ in S,‖f θ-(-Complex.I) • R‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S,a := integral_mono_ae (hfint.sub hconst).norm (integrable_const _) hbound
      _ = _ := by rw [integral_const,Measure.real,Measure.restrict_apply_univ,hSvol,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have hConstInt : (∫ _ in S,(-Complex.I) • R)=((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R := by
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,hSvol,ENNReal.toReal_ofReal (by positivity),RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
    congr 1
    exact (mul_neg _ _).trans (neg_mul _ _).symm
  refine ⟨hfint,?_⟩
  rw [←hConstInt,←integral_sub hfint hconst]
  exact hdiff

/-- Exact orientation and quantitative pole contribution of the actual
normalized clockwise indentation. The radius is allowed to shrink with
the Laplace variable. No equality to the full lateral-ray contour is
asserted in this theorem. -/
theorem actual_clockwise_pole_arc_estimate (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener, Tendsto G (nhdsWithin μ {p : ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      ∃ r L : ℝ,0<r ∧ r<1/2 ∧ 0≤L ∧ ∀ ρ : ℝ,0<ρ→ρ<r→∀ z : ℂ,‖z‖*ρ≤1 →
        let R := (2*μ)⁻¹ • thirdResonantProjection Gμ
        IntegrableOn (fun θ:ℝ=>normalizedClockwiseArc U ρ z (θ:ℂ)) (Ioo (-Real.pi) Real.pi) ∧
        ‖(∫ θ in Ioo (-Real.pi) Real.pi,normalizedClockwiseArc U ρ z (θ:ℂ))-
          ((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R‖≤
           (2*Real.pi)*(3*ρ*L*(1+|Real.log ρ|)+2*‖z‖*ρ*‖R‖) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  obtain ⟨Gμ,hGT,r,hr,hr1,L,hL,hExp⟩ := actual_slit_residue_expansion c C q hc3 hC hq hc
  refine ⟨Gμ,hGT,r,L,hr,hr1,hL,?_⟩
  intro ρ hρ hρr z hz
  let R := (2*μ)⁻¹ • thirdResonantProjection Gμ
  let S := Ioo (-Real.pi) Real.pi
  let p : ℝ→ℂ := resonanceCirclePoint ρ
  let f : ℝ→Wiener := fun θ=>normalizedClockwiseArc U ρ z (θ:ℂ)
  let a : ℝ := 3*ρ*L*(1+|Real.log ρ|)+2*‖z‖*ρ*‖R‖
  have ha : 0≤a := by unfold a;positivity
  have hp (θ : ℝ) (hθ : θ∈S) : ‖p θ-μ‖=ρ ∧ μ-p θ∈Complex.slitPlane ∧ p θ∈FirstOpenDomain := by
    let w := (Real.log ρ:ℂ)+Complex.I*(θ:ℂ)
    have hwr : w.re=Real.log ρ := by simp [w,Complex.add_re,Complex.mul_re]
    have hwi : w.im=θ := by simp [w,Complex.add_im,Complex.mul_im]
    have hw : w∈resonanceLogStrip r := by
      refine ⟨?_,?_⟩
      · rw [hwr];exact Real.log_lt_log hρ hρr
      · rw [hwi,abs_lt];exact hθ
    have hP : p θ=resonancePoint w := rfl
    have hnorm : ‖p θ-μ‖=ρ := by
      rw [hP,resonancePoint_dist,Complex.norm_exp,hwr,Real.exp_log hρ]
    refine ⟨hnorm,?_,?_⟩
    · rw [hP,resonancePoint,show μ-((firstOddResonance:ℂ)-Complex.exp w)=Complex.exp w by unfold μ;ring]
      rw [Complex.mem_slitPlane_iff]
      by_cases h0 : θ=0
      · left;rw [Complex.exp_re,hwi,h0,Real.cos_zero,mul_one];exact Real.exp_pos _
      · right;rw [Complex.exp_im,hwi]
        apply mul_ne_zero (Real.exp_pos _).ne'
        rcases lt_or_gt_of_ne h0 with hn|hpos
        · have hh := Real.sin_pos_of_pos_of_lt_pi (show 0< -θ by linarith) (show -θ<Real.pi by linarith [hθ.1])
          rw [Real.sin_neg] at hh;linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos hθ.2).ne'
    · exact (resonancePoint_domain r hr (by linarith [firstOddResonance_range.1]) w hw).1
  have hpc : Continuous p := by
    unfold p resonanceCirclePoint resonancePoint
    fun_prop
  have hfc : ContinuousOn f S := by
    intro θ hθ
    have hU := (diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc _ (hp θ hθ).2.2).continuousAt
    have hu : ContinuousAt (fun θ=>U (p θ)) θ := ContinuousAt.comp (f:=p) (g:=U) (x:=θ) hU hpc.continuousAt
    have h1 : Continuous (fun θ=>Complex.exp (-z*(p θ-μ))) := Complex.continuous_exp.comp (continuous_const.mul (hpc.sub continuous_const))
    exact (continuousAt_const.smul (h1.continuousAt.smul ((hpc.sub continuous_const).continuousAt.smul hu))).continuousWithinAt
  have hpoint (θ : ℝ) (hθ : θ∈S) : ‖f θ-(-Complex.I) • R‖≤a := by
    obtain ⟨hρEq,hslit,hdom⟩ := hp θ hθ
    have hδ0 : p θ-μ≠0 := norm_pos_iff.mp (by rw [hρEq];exact hρ)
    have hR := hExp (p θ) (by rw [hρEq];exact hρr) hslit
    change ‖U (p θ)-(p θ-μ)⁻¹ • R‖≤_ at hR
    have hR' : ‖(p θ-μ) • U (p θ)-R‖≤ρ*L*(1+|Real.log ρ|) := by
      rw [←show (p θ-μ) • (U (p θ)-(p θ-μ)⁻¹ • R)=(p θ-μ) • U (p θ)-R by simp only [smul_sub,smul_smul,mul_inv_cancel₀ hδ0,one_smul]]
      rw [norm_smul,hρEq]
      rw [hρEq] at hR
      exact (mul_le_mul_of_nonneg_left hR hρ.le).trans_eq (by ring)
    let x := -z*(p θ-μ)
    have hx : ‖x‖=‖z‖*ρ := by unfold x;rw [norm_mul,norm_neg,hρEq]
    have hE := Complex.norm_exp_sub_one_le (hx.trans_le hz)
    have hE3 : ‖Complex.exp x‖≤3 := by
      have hh := norm_sub_norm_le (Complex.exp x) (1:ℂ)
      rw [norm_one] at hh
      linarith
    change ‖(-Complex.I) • (Complex.exp x • ((p θ-μ) • U (p θ)))-(-Complex.I) • R‖≤_
    rw [←smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
    rw [show Complex.exp x • ((p θ-μ) • U (p θ))-R=
      Complex.exp x • (((p θ-μ) • U (p θ))-R)+(Complex.exp x-1) • R by simp only [smul_sub,sub_smul,one_smul];abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    apply add_le_add
    · exact (mul_le_mul hE3 hR' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_right hE (norm_nonneg _)).trans_eq (by rw [hx];ring)
  exact clockwise_arc_integral_error f R a ha hfc hpoint

end KGActual
#print axioms KGActual.actual_clockwise_pole_arc_estimate
