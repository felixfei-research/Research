import KleinGordonFarRightBankConnector
import KleinGordonNegativeAxisLogJump

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 3200000

/-- For actual truncated upper/lower Borel-Laplace rays with common
right-hand real part, the normalized difference differs from the
clockwise residue by only the integrable horizontal remainder and
exponentially small vertical connectors. No bank boundary values
are assumed: the approach height is sent to zero within the slit. -/
theorem actual_finite_lateral_jump_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (R : Wiener) (L r0 : ℝ) (hL : 0≤L) (hr0 : 0<r0) (hr01 : r0<1/2)
    (hR : ∀ p : ℂ,‖p-(firstOddResonance:ℂ)‖<r0→(firstOddResonance:ℂ)-p∈Complex.slitPlane→
      ‖diskExtendedBorel c C q hc3 hC hq hc p-(p-(firstOddResonance:ℂ))⁻¹ • R‖≤
        L*(1+|Real.log ‖p-(firstOddResonance:ℂ)‖|))
    (r x Y : ℝ) (hr : 0≤r) (hx : 0<x) (hY : 0<Y) (hxy : x+Y<r0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let μ : ℂ := (firstOddResonance:ℂ)
    let P := truncatedBorelLaplace U (r:ℂ)
    let a : ℂ := μ+(x:ℂ)
    ‖Complex.exp ((r:ℂ)*μ) • (P (a+Complex.I*(Y:ℂ))-P (a-Complex.I*(Y:ℂ)))-
      ((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R‖≤
      2*L*bankLogIntegral r x+4*Y*Real.exp (-r*x)*(‖R‖/x+L*(1+|Real.log x|)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let μ : ℂ := (firstOddResonance:ℂ)
  let P := truncatedBorelLaplace U (r:ℂ)
  let Pn : ℂ→Wiener := fun w=>Complex.exp ((r:ℂ)*μ) • P w
  let Q := normalizedRemainderPrimitive U (r:ℂ) R
  let a : ℂ := μ+(x:ℂ)
  let p : ℝ→ℂ := fun y=>a+Complex.I*(y:ℂ)
  let b : ℝ→ℂ := fun y=>μ+Complex.I*(y:ℂ)
  let Res := ((-(2*Real.pi:ℝ):ℂ)*Complex.I) • R
  let K := Real.exp (-r*x)*(‖R‖/x+L*(1+|Real.log x|))
  let J := 2*L*bankLogIntegral r x
  let D : ℝ := ‖Pn (p Y)-Pn (p (-Y))-Res‖
  let l := nhdsWithin (0:ℝ) (Ioi (0:ℝ))
  let dj : ℝ→Wiener := fun ρ=>(Complex.log (μ-p ρ)-Complex.log (μ-p (-ρ))) • R-Res
  let ec : ℝ→Wiener := fun ρ=>regularPolePrimitive (r:ℂ) R (p ρ-μ)-regularPolePrimitive (r:ℂ) R (p (-ρ)-μ)
  let det : ℝ→ℝ := fun ρ=>Real.pi*ρ*Real.exp (r*ρ)*L*(1+|Real.log ρ|)
  have hdj : Tendsto dj l (nhds 0) := by
    have h := (negative_axis_log_jump x hx).smul (tendsto_const_nhds (x:=R))
    have hs := h.sub_const Res
    change Tendsto dj l (nhds 0)
    have he : dj=(fun ρ:ℝ=>(Complex.log (-(x:ℂ)-Complex.I*(ρ:ℂ))-Complex.log (-(x:ℂ)+Complex.I*(ρ:ℂ))) • R-Res) := by
      funext ρ
      unfold dj p a
      have hu : μ-(μ+(x:ℂ)+Complex.I*(ρ:ℂ))=-(x:ℂ)-Complex.I*(ρ:ℂ) := by ring
      have hl : μ-(μ+(x:ℂ)+Complex.I*((-ρ:ℝ):ℂ))=-(x:ℂ)+Complex.I*(ρ:ℂ) := by push_cast;ring
      rw [hu,hl]
    rw [he]
    simpa only [Res,sub_self] using hs
  have hec : Tendsto ec l (nhds 0) := by
    let V := regularPolePrimitive (r:ℂ) R
    have h0 : Tendsto (fun ρ:ℝ=>ρ) l (nhds 0) := nhdsWithin_le_nhds
    have hP : Continuous p := by unfold p;fun_prop
    have hP' : Continuous (fun ρ:ℝ=>p (-ρ)) := hP.comp continuous_neg
    have hu : Tendsto (fun ρ:ℝ=>p ρ-μ) l (nhds (x:ℂ)) := by
      have hc : Continuous (fun ρ:ℝ=>p ρ-μ) := hP.sub continuous_const
      have hval : p 0-μ=(x:ℂ) := by unfold p a;simp
      have h := hc.continuousAt (x:=0) |>.tendsto.comp h0
      rwa [hval] at h
    have hl : Tendsto (fun ρ:ℝ=>p (-ρ)-μ) l (nhds (x:ℂ)) := by
      have hc : Continuous (fun ρ:ℝ=>p (-ρ)-μ) := hP'.sub continuous_const
      have hval : p (-(0:ℝ))-μ=(x:ℂ) := by unfold p a;simp
      have h := hc.continuousAt (x:=0) |>.tendsto.comp h0
      rwa [hval] at h
    have hV : ContinuousAt V (x:ℂ) := (regularPolePrimitive_hasDerivAt (r:ℂ) R (x:ℂ)).continuousAt
    simpa [ec,V] using (hV.tendsto.comp hu).sub (hV.tendsto.comp hl)
  have hdet : Tendsto det l (nhds 0) := by
    have hρ0 : Tendsto (fun ρ:ℝ=>ρ) l (nhds 0) := nhdsWithin_le_nhds
    have hlog : Tendsto (fun ρ:ℝ=>ρ*Real.log ρ) l (nhds 0) := by
      simpa only [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hlogabs : Tendsto (fun ρ:ℝ=>|ρ*Real.log ρ|) l (nhds 0) := by simpa using hlog.abs
    have hsum0 := hρ0.add hlogabs
    have hsum : Tendsto (fun ρ:ℝ=>ρ*(1+|Real.log ρ|)) l (nhds 0) := by
      apply (show Tendsto (fun ρ:ℝ=>ρ+|ρ*Real.log ρ|) l (nhds 0) by simpa using hsum0).congr'
      filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ρ hρ
      rw [abs_mul,abs_of_pos hρ]
      ring
    have hE : Tendsto (fun ρ:ℝ=>Real.exp (r*ρ)) l (nhds 1) := by simpa using (hρ0.const_mul r).rexp
    have h := (hsum.mul hE).const_mul (Real.pi*L)
    apply (show Tendsto (fun ρ:ℝ=>(Real.pi*L)*(ρ*(1+|Real.log ρ|)*Real.exp (r*ρ))) l (nhds 0) by simpa using h).congr'
    exact Eventually.of_forall (fun ρ=>by unfold det;ring)
  have hbound : ∀ᶠ ρ in l,D≤J+4*Y*K+det ρ+‖dj ρ‖+‖ec ρ‖ := by
    have hpos : ∀ᶠ ρ in l,0<ρ := self_mem_nhdsWithin
    have hlt : ∀ᶠ ρ in l,ρ<Y := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY)
    filter_upwards [hpos,hlt] with ρ hρ hρY
    have hρr : ρ<r0 := by linarith
    have hxyρ : x+|ρ|<r0 := by rw [abs_of_pos hρ];linarith
    have hxyρ' : x+|-ρ|<r0 := by rw [abs_neg];exact hxyρ
    have hUp : ‖Q (p ρ)-Q (b ρ)‖≤L*bankLogIntegral r x := by
      have hh := actual_horizontal_bank_remainder c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r x ρ hr hx.le hρ.ne' hxyρ
      change ‖Q (μ+Complex.I*(ρ:ℂ)+(x:ℂ))-Q (b ρ)‖≤_ at hh
      convert hh using 2 <;> unfold p a b <;> ring
    have hLo : ‖Q (p (-ρ))-Q (b (-ρ))‖≤L*bankLogIntegral r x := by
      have hh := actual_horizontal_bank_remainder c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r x (-ρ) hr hx.le (by linarith) hxyρ'
      change ‖Q (μ+Complex.I*((-ρ:ℝ):ℂ)+(x:ℂ))-Q (b (-ρ))‖≤_ at hh
      convert hh using 2 <;> unfold p a b <;> ring
    have hArc : ‖Q (b ρ)-Q (b (-ρ))‖≤det ρ := by
      have hh := actual_small_left_detour c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r ρ hr hρ hρr
      change ‖Q (μ-Complex.I*(ρ:ℂ))-Q (b ρ)‖≤det ρ at hh
      rw [←show b (-ρ)=μ-Complex.I*(ρ:ℂ) by unfold b;push_cast;ring,norm_sub_rev] at hh
      exact hh
    have hQ : ‖Q (p ρ)-Q (p (-ρ))‖≤J+det ρ := by
      have hh1 := norm_sub_le_norm_sub_add_norm_sub (Q (p ρ)) (Q (b ρ)) (Q (p (-ρ)))
      have hh2 := norm_sub_le_norm_sub_add_norm_sub (Q (b ρ)) (Q (b (-ρ))) (Q (p (-ρ)))
      rw [norm_sub_rev (Q (b (-ρ))) (Q (p (-ρ)))] at hh2
      unfold J
      linarith
    have hVup : ‖Pn (p Y)-Pn (p ρ)‖≤K*(2*Y) := by
      have hh := actual_far_right_bank_connector c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r x Y ρ Y hr hx hY hxy (by rw [abs_of_pos hρ];exact hρY.le) (by rw [abs_of_pos hY]) (Or.inl ⟨hρ,hY⟩)
      change ‖Complex.exp ((r:ℂ)*μ) • (P (a+(Y:ℂ)*Complex.I)-P (a+(ρ:ℂ)*Complex.I))‖≤K*(2*Y) at hh
      rw [smul_sub] at hh
      simpa only [p,Pn,mul_comm Complex.I] using hh
    have hVlo : ‖Pn (p (-ρ))-Pn (p (-Y))‖≤K*(2*Y) := by
      have hh := actual_far_right_bank_connector c C q hc3 hC hq hc R L r0 hL hr0 hr01 hR r x Y (-Y) (-ρ) hr hx hY hxy (by rw [abs_neg,abs_of_pos hY]) (by rw [abs_neg,abs_of_pos hρ];exact hρY.le) (Or.inr ⟨by linarith,by linarith⟩)
      change ‖Complex.exp ((r:ℂ)*μ) • (P (a+((-ρ:ℝ):ℂ)*Complex.I)-P (a+((-Y:ℝ):ℂ)*Complex.I))‖≤K*(2*Y) at hh
      rw [smul_sub] at hh
      simpa only [p,Pn,mul_comm Complex.I] using hh
    have hEq : Pn (p Y)-Pn (p (-Y))-Res =
          (Pn (p Y)-Pn (p ρ))+(Q (p ρ)-Q (p (-ρ)))+dj ρ+ec ρ+(Pn (p (-ρ))-Pn (p (-Y))) := by
      simp only [Q,normalizedRemainderPrimitive,Pn,dj,ec,sub_smul]
      abel
    unfold D
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_add_le ((Pn (p Y)-Pn (p ρ))+(Q (p ρ)-Q (p (-ρ)))+dj ρ) (ec ρ)
    have h2 := norm_add_le ((Pn (p Y)-Pn (p ρ))+(Q (p ρ)-Q (p (-ρ)))) (dj ρ)
    have h3 := norm_add_le (Pn (p Y)-Pn (p ρ)) (Q (p ρ)-Q (p (-ρ)))
    linarith
  have hlim : Tendsto (fun ρ=>J+4*Y*K+det ρ+‖dj ρ‖+‖ec ρ‖) l (nhds (J+4*Y*K)) := by
    simpa only [norm_zero,add_zero] using (((tendsto_const_nhds (x:=J+4*Y*K)).add hdet).add hdj.norm).add hec.norm
  haveI : NeBot l := nhdsGT_neBot (0:ℝ)
  have hfinal : D≤J+4*Y*K := ge_of_tendsto hlim hbound
  change ‖Complex.exp ((r:ℂ)*μ) • (P (a+Complex.I*(Y:ℂ))-P (a-Complex.I*(Y:ℂ)))-Res‖≤_
  rw [smul_sub,←show p Y=a+Complex.I*(Y:ℂ) from rfl,←show p (-Y)=a-Complex.I*(Y:ℂ) by unfold p;push_cast;ring]
  change D≤_
  exact hfinal.trans_eq (by unfold J K;ring)

end KGActual
#print axioms KGActual.actual_finite_lateral_jump_bound
