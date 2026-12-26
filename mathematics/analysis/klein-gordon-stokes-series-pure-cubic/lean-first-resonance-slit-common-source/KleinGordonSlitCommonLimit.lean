import KleinGordonSlitLogDerivativeBound

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2100000

/-- One source endpoint throughout the actual two-bank slit, including
all exterior approaches, with quantitative angular comparison to the
positive real-left source. No fixed angular margin is required. -/
theorem actual_slit_common_source_limit (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let G := nonlinearAnalyticSource c U
    let μ : ℂ := (firstOddResonance:ℂ)
    ∃ Gμ : Wiener,
      Tendsto G (nhdsWithin μ {p : ℂ | μ-p∈Complex.slitPlane}) (nhds Gμ) ∧
      Tendsto G (nhdsWithin μ {p : ℂ | ‖p‖<firstOddResonance}) (nhds Gμ) ∧
      ∃ r : ℝ,0<r ∧ r<1/2 ∧ ∃ L : ℝ,0≤L ∧ ∀ p : ℂ,
        ‖p-μ‖<r → μ-p∈Complex.slitPlane →
        ‖G p-G ((firstOddResonance-‖p-μ‖:ℝ):ℂ)‖≤L*‖p-μ‖*(1+|Real.log ‖p-μ‖|) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let G := nonlinearAnalyticSource c U
  let μ : ℂ := (firstOddResonance:ℂ)
  let GS : ℂ→Wiener := fun w=>G (resonancePoint w)
  obtain ⟨r,hr,hr1,M,hM,hder⟩ := actual_slit_log_source_derivative_bound c C q hc3 hC hq hc
  obtain ⟨Gμ,hGμ,hR⟩ := actual_first_disk_interior_residue_limit c C q hc3 hC hq hc
  let L := M*Real.pi
  have hL : 0≤L := by unfold L;positivity
  have hcmp (p : ℂ) (hp : ‖p-μ‖<r) (hs : μ-p∈Complex.slitPlane) :
      ‖G p-G ((firstOddResonance-‖p-μ‖:ℝ):ℂ)‖≤L*‖p-μ‖*(1+|Real.log ‖p-μ‖|) := by
    obtain ⟨w,hw,hwEq⟩ := resonanceLogStrip_covers_slit r hr p hp hs
    let w0 : ℂ := (w.re:ℂ)
    have hw0 : w0∈resonanceLogStrip r := by refine ⟨hw.1,?_⟩;simp [w0,Real.pi_pos]
    let S : Set ℂ := {z | z.re=w.re ∧ |z.im|<Real.pi}
    have hS : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change x.re=w.re ∧ |x.im|<Real.pi at hx
      change y.re=w.re ∧ |y.im|<Real.pi at hy
      change (a • x+b • y).re=w.re ∧ |(a • x+b • y).im|<Real.pi
      simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
      constructor
      · rw [hx.1,hy.1,←add_mul,hab,one_mul]
      · have hh := abs_add_le (a*x.im) (b*y.im)
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at hh
        have hm : max |x.im| |y.im|<Real.pi := max_lt hx.2 hy.2
        calc
          _ ≤ a*|x.im|+b*|y.im| := hh
          _ ≤ a*max |x.im| |y.im|+b*max |x.im| |y.im| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          _ = max |x.im| |y.im| := by rw [←add_mul,hab,one_mul]
          _ < _ := hm
    have hsubset : S⊆resonanceLogStrip r := fun z hz=>⟨hz.1 ▸ hw.1,hz.2⟩
    have h0S : w0∈S := by refine ⟨by simp [w0],?_⟩;simp [w0,Real.pi_pos]
    have hwS : w∈S := ⟨rfl,hw.2⟩
    have hds : ∀ z∈S,DifferentiableAt ℂ GS z := fun z hz=>(hder z (hsubset hz)).1
    have hnorm : ∀ z∈S,‖deriv GS z‖≤M*Real.exp w.re*(1+|w.re|) := by
      intro z hz
      have h := (hder z (hsubset hz)).2
      change ‖deriv GS z‖≤_ at h
      rw [Complex.norm_exp,hz.1] at h
      exact h
    have hh := hS.norm_image_sub_le_of_norm_deriv_le hds hnorm h0S hwS
    have hdist : ‖w-w0‖≤Real.pi := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simpa [w0,Complex.sub_re,Complex.sub_im] using hw.2.le
    have hRdist : ‖p-μ‖=Real.exp w.re := by rw [←hwEq,resonancePoint_dist,Complex.norm_exp]
    have hlog : Real.log ‖p-μ‖=w.re := by rw [hRdist,Real.log_exp]
    have hp0 : resonancePoint w0=((firstOddResonance-‖p-μ‖:ℝ):ℂ) := by
      rw [hRdist,resonancePoint]
      change (firstOddResonance:ℂ)-Complex.exp (w.re:ℂ)=_
      rw [←Complex.ofReal_exp,Complex.ofReal_sub]
    rw [←hp0,hRdist,Real.log_exp,←hwEq]
    change ‖GS w-GS w0‖≤L*Real.exp w.re*(1+|w.re|)
    exact hh.trans (by unfold L;nlinarith [mul_le_mul_of_nonneg_left hdist (show 0≤M*Real.exp w.re*(1+|w.re|) by positivity)])
  refine ⟨Gμ,?_,hGμ,r,hr,hr1,L,hL,hcmp⟩
  let flt := nhdsWithin μ {p : ℂ | μ-p∈Complex.slitPlane}
  have hdist0 : Tendsto (fun p:ℂ=>‖p-μ‖) flt (nhds 0) := by
    have h : ContinuousAt (fun p:ℂ=>‖p-μ‖) μ := (continuous_id.sub continuous_const).norm.continuousAt
    simpa using h.tendsto.comp (show Tendsto id flt (nhds μ) from nhdsWithin_le_nhds)
  have hdpos : ∀ᶠ p in flt,0<‖p-μ‖ := by
    filter_upwards [self_mem_nhdsWithin (a:=μ) (s:={p:ℂ | μ-p∈Complex.slitPlane})] with p hp
    apply norm_pos_iff.mpr
    intro hz
    exact (Complex.slitPlane_ne_zero hp) (by apply neg_eq_zero.mp;rw [neg_sub,hz])
  have hplimit : Tendsto (fun p:ℂ=>((firstOddResonance-‖p-μ‖:ℝ):ℂ)) flt
      (nhdsWithin μ {p:ℂ | ‖p‖<firstOddResonance}) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hdist0.const_sub firstOddResonance),?_⟩
    have he := hdist0.eventually (isOpen_Iio.mem_nhds (show (0:ℝ)<firstOddResonance from by linarith [firstOddResonance_range.1]))
    filter_upwards [hdpos,he] with p hp hd
    change ‖((firstOddResonance-‖p-μ‖:ℝ):ℂ)‖<firstOddResonance
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hd)]
    linarith
  have hgRef : Tendsto (fun p:ℂ=>G ((firstOddResonance-‖p-μ‖:ℝ):ℂ)) flt (nhds Gμ) := hGμ.comp hplimit
  have hsmall : Tendsto (fun p:ℂ=>L*‖p-μ‖*(1+|Real.log ‖p-μ‖|)) flt (nhds 0) := by
    have hpos : Tendsto (fun p:ℂ=>‖p-μ‖) flt (nhdsWithin 0 (Ioi (0:ℝ))) :=
      tendsto_nhdsWithin_iff.2 ⟨hdist0,hdpos⟩
    have hlog : Tendsto (fun x:ℝ=>x*Real.log x) (nhdsWithin 0 (Ioi (0:ℝ))) (nhds 0) := by simpa only [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hlog' : Tendsto (fun p:ℂ=>|‖p-μ‖*Real.log ‖p-μ‖|) flt (nhds 0) := by simpa using (hlog.comp hpos).abs
    have hsum : Tendsto (fun p:ℂ=>L*(‖p-μ‖+|‖p-μ‖*Real.log ‖p-μ‖|)) flt (nhds 0) := by
      simpa only [add_zero,mul_zero] using (hdist0.add hlog').const_mul L
    apply hsum.congr'
    filter_upwards [hdpos] with p hp
    rw [abs_mul,abs_of_pos hp]
    ring
  have hdiff : Tendsto (fun p:ℂ=>G p-G ((firstOddResonance-‖p-μ‖:ℝ):ℂ)) flt (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ hsmall
    filter_upwards [hdist0.eventually (isOpen_Iio.mem_nhds hr),self_mem_nhdsWithin (a:=μ) (s:={p:ℂ | μ-p∈Complex.slitPlane})] with p hp hs
    exact hcmp p hp hs
  have hresult := hdiff.add hgRef
  change Tendsto (fun p:ℂ=>G p) flt (nhds Gμ)
  simpa only [sub_add_cancel,zero_add] using hresult

end KGActual
#print axioms KGActual.actual_slit_common_source_limit
