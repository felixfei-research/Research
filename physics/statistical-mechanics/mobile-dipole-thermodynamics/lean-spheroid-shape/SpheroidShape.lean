import EllipsoidTrace
import EllipsoidResponse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Set Filter
open scoped Topology

namespace DipoleSpheroid
noncomputable def rawAxis (a c t : ℝ) : ℝ :=
  (a^2*c/2) / ((c^2+t)*Real.sqrt ((a^2+t)^2*(c^2+t)))
noncomputable def axial (a c : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), rawAxis a c t
noncomputable def envelope (u : ℝ) : ℝ := ((1+u)*Real.sqrt (1+u))⁻¹
noncomputable def kernel (r u : ℝ) : ℝ := ((1+r^2*u)*((1+u)*Real.sqrt (1+u)))⁻¹
noncomputable def axialRatio (r : ℝ) : ℝ := (2:ℝ)⁻¹ * (∫ t in Ioi (0:ℝ), kernel r t)

theorem scaled_kernel (a c u : ℝ) (ha : 0<a) (hc : 0<c) (hu : 0<u) :
    c^2*rawAxis a c (c^2*u) = (2:ℝ)⁻¹*kernel (c/a) u := by
  have h1 : 0 < a^2+c^2*u := by positivity
  have h2 : 0 < c^2+c^2*u := by positivity
  have h3 : 0 < 1+u := by positivity
  unfold rawAxis kernel
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h1.le,
    show c^2+c^2*u=c^2*(1+u) by ring, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  field_simp [ha.ne',hc.ne',h1.ne',h2.ne',h3.ne',(Real.sqrt_pos.2 h3).ne']
  <;> ring

theorem axial_eq_ratio (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    axial a c = axialRatio (c/a) := by
  have h : 0<c^2 := by positivity
  have hh := integral_comp_mul_left_Ioi (rawAxis a c) 0 h
  rw [mul_zero,smul_eq_mul,← axial] at hh
  have hi : c^2*(∫ x in Ioi (0:ℝ), rawAxis a c (c^2*x)) = axial a c := by
    rw [hh]
    field_simp
  rw [← hi,← integral_const_mul]
  unfold axialRatio
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => scaled_kernel a c u ha hc hu

theorem envelope_nonneg {u : ℝ} (hu : u ∈ Ioi (0:ℝ)) : 0 ≤ envelope u := by
  unfold envelope
  have : 0<u := hu
  positivity

theorem envelope_rpow {u : ℝ} (hu : 0<u) : envelope u = (1+u)^(-(3/2):ℝ) := by
  have hp : 0<1+u := by positivity
  rw [envelope,Real.sqrt_eq_rpow]
  conv_lhs => rw (occs := .pos [1]) [← Real.rpow_one (1+u)]
  rw [← Real.rpow_add hp,← Real.rpow_neg hp.le]
  norm_num

theorem envelope_integrable : IntegrableOn envelope (Ioi (0:ℝ)) := by
  have hTail : IntegrableOn envelope (Ioi (1:ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3/2 : ℝ)) (by norm_num) zero_lt_one).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact (measurable_id.const_add 1).mul ((measurable_id.const_add 1).sqrt) |>.inv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1<u := hu
      have hu0 : 0<u := zero_lt_one.trans hu1
      rw [Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg hu0),envelope_rpow hu0]
      exact Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by norm_num)
  have hHead : IntegrableOn envelope (Ioc (0:ℝ) 1) := by
    apply (ContinuousOn.intervalIntegrable (a := 0) (b := 1) (μ := volume) ?_).1
    rw [uIcc_of_le zero_le_one]
    unfold envelope
    apply ContinuousOn.inv₀ (by fun_prop)
    intro u hu
    have hh : 0 < 1+u := by linarith [hu.1]
    exact (mul_pos hh (Real.sqrt_pos.2 hh)).ne'
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 by
    ext u
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt u 1 with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr h'
    · rintro (h|h)
      · exact h.1
      · linarith]
  exact hHead.union hTail

theorem kernel_pos (r : ℝ) {u : ℝ} (hu : 0<u) : 0 < kernel r u := by
  unfold kernel
  positivity

theorem kernel_le_envelope (r : ℝ) {u : ℝ} (hu : 0<u) : kernel r u ≤ envelope u := by
  unfold kernel envelope
  apply inv_anti₀
  · positivity
  · have hp : 0 ≤ r^2*u*((1+u)*Real.sqrt (1+u)) := by positivity
    nlinarith

theorem kernel_meas (r : ℝ) : Measurable (kernel r) := by
  unfold kernel
  exact (((measurable_id.const_mul (r^2)).const_add 1).mul
    ((measurable_id.const_add 1).mul (measurable_id.const_add 1).sqrt)).inv

theorem kernel_integrable (r : ℝ) : IntegrableOn (kernel r) (Ioi (0:ℝ)) := by
  refine envelope_integrable.mono' (kernel_meas r).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs,abs_of_pos (kernel_pos r hu)]
  exact kernel_le_envelope r hu

theorem kernel_strict {r s u : ℝ} (hr : 0≤r) (hrs : r<s) (hu : 0<u) :
    kernel s u < kernel r u := by
  have hn : 0 < (1+u)*Real.sqrt (1+u) := by positivity
  unfold kernel
  apply inv_strictAnti₀
  · positivity
  have hsq : r^2<s^2 := by nlinarith
  exact mul_lt_mul_of_pos_right (by nlinarith [mul_pos (sub_pos.mpr hsq) hu]) hn

theorem axial_ratio_strict {r s : ℝ} (hr : 0≤r) (hrs : r<s) :
    axialRatio s < axialRatio r := by
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  rw [← sub_pos,← integral_sub (kernel_integrable r) (kernel_integrable s)]
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((kernel_integrable r).sub (kernel_integrable s))).2
  · have he : Function.support (kernel r - kernel s) ∩ Ioi 0 = Ioi 0 := by
      ext u
      change ((kernel r u-kernel s u ≠ 0) ∧ 0<u) ↔ 0<u
      exact ⟨fun h=>h.2,fun hu=>⟨ne_of_gt (sub_pos.mpr (kernel_strict hr hrs hu)),hu⟩⟩
    rw [he,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (sub_pos.mpr (kernel_strict hr hrs hu)).le

theorem axial_ratio_pos (r : ℝ) : 0 < axialRatio r := by
  apply mul_pos (by norm_num)
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (kernel_integrable r)).2
  · have he : Function.support (kernel r) ∩ Ioi 0 = Ioi 0 := by
      ext u
      change (kernel r u ≠ 0 ∧ 0<u) ↔ 0<u
      exact ⟨fun h=>h.2,fun hu=>⟨ne_of_gt (kernel_pos r hu),hu⟩⟩
    rw [he,Real.volume_Ioi]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (kernel_pos r hu).le

theorem axial_ratio_needle : Tendsto axialRatio atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => ∫ u in Ioi (0:ℝ), kernel r u) atTop (𝓝 (∫ _u in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence envelope
      (Eventually.of_forall (fun r => (kernel_meas r).aestronglyMeasurable)) ?_ envelope_integrable ?_
    · exact Eventually.of_forall fun r => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs,abs_of_pos (kernel_pos r hu)]
        exact kernel_le_envelope r hu
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0<u := hu
      have hs : Tendsto (fun r : ℝ => r^2) atTop atTop := tendsto_pow_atTop (by decide)
      have hd : Tendsto (fun r : ℝ => (1+r^2*u)*((1+u)*Real.sqrt (1+u))) atTop atTop :=
        (tendsto_atTop_add_const_left _ (1:ℝ) (hs.atTop_mul_const hu')).atTop_mul_const (by positivity)
      exact hd.inv_tendsto_atTop
  simpa [axialRatio] using h.const_mul ((2:ℝ)⁻¹)

theorem envelope_integral : (∫ u in Ioi (0:ℝ), envelope u) = 2 := by
  let F (u : ℝ) := -2 * (1+u)^(-(1/2):ℝ)
  have hd (u : ℝ) (hu : u ∈ Ici (0:ℝ)) : HasDerivAt F (envelope u) u := by
    have hpos : 0 < 1+u := by linarith [show 0≤u from hu]
    have hh := (((hasDerivAt_id u).const_add (1:ℝ)).rpow_const (p := (-(1/2):ℝ))
      (Or.inl hpos.ne')).const_mul (-2:ℝ)
    change HasDerivAt F (-2 * (1 * (-(1/2)) * (1+u)^ (-(1/2)-1:ℝ))) u at hh
    convert hh using 1
    have he : -(1/2:ℝ)-1 = -(3/2) := by norm_num
    rw [he]
    norm_num
    rcases eq_or_lt_of_le (show 0≤u from hu) with hz|hz
    · simp [← hz,envelope]
    · rw [envelope_rpow hz]; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)
    simpa [F,Function.comp_def] using hh.const_mul (-2:ℝ)
  have hE := integral_Ioi_of_hasDerivAt_of_tendsto' hd envelope_integrable ht
  simpa [F] using hE

theorem axial_ratio_lt_one {r : ℝ} (hr : 0<r) : axialRatio r < 1 := by
  have h1 : axialRatio 0 = 1 := by
    unfold axialRatio
    have he : kernel 0 = envelope := by ext u; simp [kernel,envelope]
    rw [he,envelope_integral]
    norm_num
  rw [← h1]
  exact axial_ratio_strict le_rfl hr

noncomputable def transverse (a c : ℝ) : ℝ :=
  (a*a*c/2) * ∫ t in Ioi (0:ℝ), EllipsoidTrace.density a a a c t

theorem axial_rewrite (a c : ℝ) :
    axial a c = (a*a*c/2) * ∫ t in Ioi (0:ℝ), EllipsoidTrace.density c a a c t := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  unfold rawAxis EllipsoidTrace.density EllipsoidTrace.W EllipsoidTrace.product EllipsoidTrace.factor
  rw [sq]
  ring

theorem actual_transverse_eq (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    transverse a c = (1-axial a c)/2 := by
  let W := EllipsoidTrace.W a a c
  have hw : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hu0 : 0≤u := zero_le_one.trans hu
    have ha' : u ≤ a^2+u := by nlinarith [sq_nonneg a]
    have hc' : 1 ≤ c^2+u := by nlinarith [sq_nonneg c]
    have hb := mul_le_mul ha' ha' hu0 (by positivity : 0≤a^2+u)
    have hbc := mul_le_mul hb hc' zero_le_one (by positivity : 0≤(a^2+u)*(a^2+u))
    change u ≤ Real.sqrt ((a^2+u)*(a^2+u)*(c^2+u))
    apply (Real.le_sqrt hu0 (by positivity)).2
    simpa [pow_two] using hbc
  have ht : Tendsto (EllipsoidTrace.invWeight a a c) atTop (𝓝 0) := by
    simpa [EllipsoidTrace.invWeight,W,div_eq_mul_inv] using hw.inv_tendsto_atTop.const_mul (a*a*c)
  let P := EllipsoidTrace.density a a a c
  let Q := EllipsoidTrace.density c a a c
  let b := a*a*c/2
  have hb : 0<b := by dsimp [b]; positivity
  have hp (u : ℝ) (hu : 0<u) : 0≤P u := div_nonneg zero_le_one
    (mul_nonneg (EllipsoidTrace.factor_pos ha hu.le).le (EllipsoidTrace.W_pos ha ha hc hu.le).le)
  have hq (u : ℝ) (hu : 0<u) : 0≤Q u := div_nonneg zero_le_one
    (mul_nonneg (EllipsoidTrace.factor_pos hc hu.le).le (EllipsoidTrace.W_pos ha ha hc hu.le).le)
  have hd (u : ℝ) (hu : u ∈ Ici (0:ℝ)) :
      HasDerivAt (EllipsoidTrace.invWeight a a c) (-(b*(P u+P u+Q u))) u := by
    convert EllipsoidTrace.invWeight_deriv a a c u ha ha hc hu using 1
    dsimp [b,P,Q]
    ring
  have hi := integrableOn_Ioi_deriv_of_nonpos' hd
    (fun u hu => neg_nonpos.mpr (mul_nonneg hb.le (by linarith [hp u hu,hq u hu]))) ht
  have hplus : IntegrableOn (fun u => b*(P u+P u+Q u)) (Ioi (0:ℝ)) := by
    have hh : Integrable (-(fun u => b*(P u+P u+Q u))) (volume.restrict (Ioi (0:ℝ))) := hi
    exact integrable_neg_iff.mp hh
  have mf (x : ℝ) : Measurable (EllipsoidTrace.factor x) := measurable_id.const_add _
  have mw : Measurable (EllipsoidTrace.W a a c) := ((mf a).mul (mf a) |>.mul (mf c)).sqrt
  have md (x : ℝ) : Measurable (fun u => b*EllipsoidTrace.density x a a c u) :=
    (measurable_const.div ((mf x).mul mw)).const_mul _
  have hpI : IntegrableOn (fun u => b*P u) (Ioi (0:ℝ)) := by
    apply hplus.mono'
    · exact (md a).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb.le (hp u hu))]
      exact mul_le_mul_of_nonneg_left (by linarith [hp u hu,hq u hu]) hb.le
  have hqI : IntegrableOn (fun u => b*Q u) (Ioi (0:ℝ)) := by
    apply hplus.mono'
    · exact (md c).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb.le (hq u hu))]
      exact mul_le_mul_of_nonneg_left (by linarith [hp u hu,hq u hu]) hb.le
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  have hs : (fun u => b*(P u+P u+Q u)) = (fun u => b*P u)+(fun u => b*P u)+(fun u => b*Q u) := by
    ext u
    change b*(P u+P u+Q u)=b*P u+b*P u+b*Q u
    ring
  change (∫ u in Ioi (0:ℝ), -(fun u => b*(P u+P u+Q u)) u) = _ at heq
  rw [integral_neg,hs] at heq
  change -(∫ u in Ioi (0:ℝ), (b*P u+b*P u)+b*Q u)=_ at heq
  have hp2 : IntegrableOn (fun u => b*P u+b*P u) (Ioi (0:ℝ)) := hpI.add hpI
  rw [integral_add hp2 hqI,integral_add hpI hpI,
    EllipsoidTrace.initial_weight a a c ha ha hc] at heq
  simp only [integral_const_mul] at heq
  rw [axial_rewrite,transverse]
  dsimp [b,P,Q] at heq
  linarith only [heq]

section Variational
open DipoleResponse
local notation "⟪" x "," y "⟫" => @inner ℝ _ _ x y
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

noncomputable def spheroidTensor (e : V) (z : ℝ) : V →L[ℝ] V :=
  ((1-z)/2) • ContinuousLinearMap.id ℝ V + (z-(1-z)/2) • (innerSL ℝ e).smulRight e

theorem spheroidTensor_apply (e m : V) (z : ℝ) :
    spheroidTensor e z m = ((1-z)/2) • m + ((z-(1-z)/2)*⟪e,m⟫) • e := by
  simp [spheroidTensor,smul_smul]

theorem spheroidTensor_bilinear (e m n : V) (z : ℝ) :
    ⟪spheroidTensor e z m,n⟫ = ((1-z)/2)*⟪m,n⟫ + (z-(1-z)/2)*⟪e,m⟫*⟪e,n⟫ := by
  rw [spheroidTensor_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem spheroidTensor_symm (e m n : V) (z : ℝ) :
    ⟪spheroidTensor e z m,n⟫ = ⟪spheroidTensor e z n,m⟫ := by
  rw [spheroidTensor_bilinear,spheroidTensor_bilinear,real_inner_comm n m]
  ring

theorem spheroidTensor_pd (e m : V) (z : ℝ) (he : ‖e‖=1) (hz : 0<z) (hz1 : z<1)
    (hm : m≠0) : 0<⟪spheroidTensor e z m,m⟫ := by
  rw [spheroidTensor_bilinear,real_inner_self_eq_norm_sq]
  have hc := abs_real_inner_le_norm e m
  rw [he,one_mul] at hc
  have h0 : 0<‖m‖ := norm_pos_iff.mpr hm
  have hc2 : ⟪e,m⟫^2 ≤ ‖m‖^2 := by
    calc
      ⟪e,m⟫^2 = |⟪e,m⟫|^2 := (sq_abs _).symm
      _ ≤ ‖m‖^2 := pow_le_pow_left₀ (abs_nonneg _) hc _
  let q := ⟪e,m⟫^2
  let v := ‖m‖^2-q
  have hq : 0≤q := sq_nonneg _
  have hv : 0≤v := sub_nonneg.mpr hc2
  have hsum : 0<q+v := by dsimp [v]; ring_nf; positivity
  have H : 0 < ((1-z)/2)*v+z*q := by
    rcases lt_or_eq_of_le hv with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg hz.le hq)
    · have hq' : 0<q := by linarith
      rw [←h,mul_zero,zero_add]
      exact mul_pos hz hq'
  calc
    0 < ((1-z)/2)*v+z*q := H
    _ = ((1-z)/2)*‖m‖^2 + (z-(1-z)/2)*⟪e,m⟫*⟪e,m⟫ := by dsimp [q,v]; ring

noncomputable def halfTurn (e m : V) : V := (2*⟪e,m⟫) • e-m

theorem halfTurn_axis (e m : V) (he : ‖e‖=1) : ⟪e,halfTurn e m⟫ = ⟪e,m⟫ := by
  rw [halfTurn,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  ring

theorem halfTurn_sqnorm (e m : V) (he : ‖e‖=1) : ‖halfTurn e m‖^2 = ‖m‖^2 := by
  rw [← real_inner_self_eq_norm_sq,halfTurn,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  rw [real_inner_comm m e,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  ring

theorem optimizer_axial {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (e : V) (he : ‖e‖=1)
    (hS : ∀ x∈S, halfTurn e x∈S) (hG : ∀ x∈S, g (halfTurn e x)=g x)
    (z : ℝ) (hz : 0<z) (hz1 : z<1)
    (q : ℝ) (m : V) (hm : Minimizes S (appliedCost g (spheroidTensor e z).toLinearMap (2*Real.pi) (q • e)) m) :
    m = ⟪e,m⟫ • e := by
  let N := spheroidTensor e z
  let f := appliedCost g N.toLinearMap (2*Real.pi) (q • e)
  have hturn (x : V) (hx : x∈S) : f (halfTurn e x)=f x := by
    simp only [f,appliedCost,fieldCost,energy,ContinuousLinearMap.coe_coe,N,
      hG x hx,real_inner_smul_left,spheroidTensor_bilinear,halfTurn_axis e x he,
      real_inner_self_eq_norm_sq,halfTurn_sqnorm e x he]
  have hh : Minimizes S f (halfTurn e m) := ⟨hS m hm.1,fun x hx => (hturn m hm.1).symm ▸ hm.2 x hx⟩
  have heq := minimizer_unique hg N.toLinearMap (spheroidTensor_symm e · · z) (2*Real.pi)
    (fun x hx => mul_pos (by positivity) (spheroidTensor_pd e x z he hz hz1 hx))
    (q • e) m (halfTurn e m) hm hh
  unfold halfTurn at heq
  have H : (2:ℝ) • m = (2*⟪e,m⟫) • e := by
    have h' := congrArg (fun x : V => x+m) heq
    simpa [two_smul] using h'
  rw [mul_smul] at H
  exact (smul_right_injective V (by norm_num : (2:ℝ)≠0)) H

theorem axis_energy (e : V) (he : ‖e‖=1) (z t : ℝ) :
    ⟪spheroidTensor e z (t • e),t • e⟫ = z*t^2 := by
  rw [spheroidTensor_bilinear]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he,
    norm_smul,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem reduced_spheroid_shape_dependence
    {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (hcl : IsClosed (closedEpigraphSet S g)) (L R : ℝ)
    (hb : S ⊆ Metric.closedBall 0 R) (hL : ∀ x∈S, L≤g x)
    (e : V) (he : ‖e‖=1) (h0 : 0∈S)
    (hS : ∀ x∈S, halfTurn e x∈S) (hG : ∀ x∈S, g (halfTurn e x)=g x)
    (t : ℝ) (ht : 0<t) (htS : t • e ∈ S)
    (q : ℝ) (hq : (g (t • e)-g 0+2*Real.pi*t^2)/t < q)
    (a c a' c' : ℝ) (ha : 0<a) (hc : 0<c) (ha' : 0<a') (hc' : 0<c')
    (hshape : c/a < c'/a') :
    ellipsoidFreeEnergy S g (spheroidTensor e (axial a' c')).toLinearMap (q • e) <
      ellipsoidFreeEnergy S g (spheroidTensor e (axial a c)).toLinearMap (q • e) := by
  rw [axial_eq_ratio a c ha hc,axial_eq_ratio a' c' ha' hc']
  let z := axialRatio (c/a)
  let z' := axialRatio (c'/a')
  have hz : 0<z := axial_ratio_pos _
  have hz' : 0<z' := axial_ratio_pos _
  have hz1 : z<1 := axial_ratio_lt_one (div_pos hc ha)
  have hz1' : z'<1 := axial_ratio_lt_one (div_pos hc' ha')
  have hzz : z'<z := axial_ratio_strict (div_nonneg hc.le ha.le) hshape
  let N := spheroidTensor e z
  let N' := spheroidTensor e z'
  obtain ⟨m,hm,_⟩ := exact_ellipsoid_internal_field_eq4 ⟨0,h0⟩ hg hcl L R hb hL N
    (spheroidTensor_symm e · · z) (spheroidTensor_pd e · z he hz hz1) (q•e)
  obtain ⟨m',hm',_⟩ := exact_ellipsoid_internal_field_eq4 ⟨0,h0⟩ hg hcl L R hb hL N'
    (spheroidTensor_symm e · · z') (spheroidTensor_pd e · z' he hz' hz1') (q•e)
  have hax := optimizer_axial hg e he hS hG z hz hz1 q m hm.1
  have htrial : appliedCost g N.toLinearMap (2*Real.pi) (q•e) (t•e) <
      appliedCost g N.toLinearMap (2*Real.pi) (q•e) 0 := by
    simp only [appliedCost,fieldCost,energy,ContinuousLinearMap.coe_coe,N,LinearMap.map_zero,
      ContinuousLinearMap.map_zero,inner_zero_left,inner_zero_right,mul_zero,sub_zero,add_zero,
      axis_energy e he,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    rw [div_lt_iff₀ ht] at hq
    have hbz := mul_lt_mul_of_pos_left hz1 (show 0<2*Real.pi*t^2 by positivity)
    nlinarith
  have hnz : m ≠ 0 := by
    intro hz
    have hh := hm.1.2 _ htS
    rw [hz] at hh
    exact (not_lt_of_ge hh) htrial
  have hnz' : ⟪e,m⟫ ≠ 0 := by
    intro h
    exact hnz (by simpa [h] using hax)
  have hAt : appliedCost g N'.toLinearMap (2*Real.pi) (q•e) m <
      appliedCost g N.toLinearMap (2*Real.pi) (q•e) m := by
    unfold appliedCost energy
    apply add_lt_add_left
    apply mul_lt_mul_of_pos_left _ (by positivity)
    change ⟪spheroidTensor e z' m,m⟫ < ⟪spheroidTensor e z m,m⟫
    nth_rw 1 2 3 4 [hax]
    rw [axis_energy e he,axis_energy e he]
    exact mul_lt_mul_of_pos_right hzz (sq_pos_of_ne_zero hnz')
  change sInf _ < sInf _
  rw [attained_inf_eq hm'.1,attained_inf_eq hm.1]
  exact (hm'.1.2 m hm.1.1).trans_lt hAt

/-- The spheroidal tensor, with both axial and transverse entries the actual improper integrals of Eq. (21). -/
noncomputable def physicalTensor (e : V) (a c : ℝ) : V →L[ℝ] V :=
  transverse a c • ContinuousLinearMap.id ℝ V +
    (axial a c-transverse a c) • (innerSL ℝ e).smulRight e

theorem physical_tensor_eq (e : V) (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    physicalTensor e a c = spheroidTensor e (axial a c) := by
  unfold physicalTensor spheroidTensor
  rw [actual_transverse_eq a c ha hc]

theorem actual_reduced_spheroid_shape_dependence
    {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (hcl : IsClosed (closedEpigraphSet S g)) (L R : ℝ)
    (hb : S ⊆ Metric.closedBall 0 R) (hL : ∀ x∈S, L≤g x)
    (e : V) (he : ‖e‖=1) (h0 : 0∈S)
    (hS : ∀ x∈S, halfTurn e x∈S) (hG : ∀ x∈S, g (halfTurn e x)=g x)
    (t : ℝ) (ht : 0<t) (htS : t • e ∈ S) :
    ∃ q₀ > (0:ℝ), ∀ q > q₀, ∀ (a c a' c' : ℝ),
      0<a → 0<c → 0<a' → 0<c' → c/a < c'/a' →
      ellipsoidFreeEnergy S g (physicalTensor e a' c').toLinearMap (q • e) <
        ellipsoidFreeEnergy S g (physicalTensor e a c).toLinearMap (q • e) := by
  let qBase := (g (t • e)-g 0+2*Real.pi*t^2)/t
  refine ⟨1+max 0 qBase,by linarith [le_max_left 0 qBase],?_⟩
  intro q hq a c a' c' ha hc ha' hc' hshape
  have hq' : qBase < q := by linarith [le_max_right 0 qBase]
  change (g (t • e)-g 0+2*Real.pi*t^2)/t < q at hq'
  rw [physical_tensor_eq e a c ha hc,physical_tensor_eq e a' c' ha' hc']
  exact reduced_spheroid_shape_dependence hg hcl L R hb hL e he h0 hS hG t ht htS q hq' a c a' c' ha hc ha' hc' hshape

end Variational

theorem actual_axial_needle_fixed_radius (a : ℝ) (ha : 0<a) :
    Tendsto (axial a) atTop (𝓝 0) := by
  have h := axial_ratio_needle.comp (tendsto_id.atTop_div_const ha)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with c hc
  exact (axial_eq_ratio a c ha (zero_lt_one.trans_le hc)).symm

end DipoleSpheroid
