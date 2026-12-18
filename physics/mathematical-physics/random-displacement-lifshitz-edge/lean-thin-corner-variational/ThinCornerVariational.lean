import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators ContDiff

namespace LifshitzVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [IsAddHaarMeasure μ]

noncomputable def mass (f : E→ℝ) : ℝ := ∫ x, (f x)^2 ∂μ
noncomputable def qMass (p : ℝ) (f : E→ℝ) : ℝ := ∫ x, |f x|^p ∂μ
noncomputable def kinetic (B : E →L[ℝ] E) (f : E→ℝ) : ℝ :=
  ∫ x, ‖(fderiv ℝ f x).comp B‖^2 ∂μ

@[ext] structure Test where
  f : E→ℝ
  smooth : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f
  compact : HasCompactSupport f
  nonnegative : ∀ x, 0≤f x
  normalized : mass μ f=1

noncomputable def amp (ell : ℝ) : ℝ := ell^(-(Module.finrank ℝ E:ℝ)/2)
noncomputable def dilate (ell : ℝ) (f : E→ℝ) (x : E) : ℝ := amp (E:=E) ell * f (ell⁻¹ • x)

theorem amp_pos {ell : ℝ} (h : 0<ell) : 0<amp (E:=E) ell := Real.rpow_pos_of_pos h _

theorem mass_dilate (f : E→ℝ) {ell : ℝ} (h : 0<ell) :
    mass μ (dilate ell f)=mass μ f := by
  unfold mass dilate
  simp_rw [mul_pow,integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun x => (f x)^2) h.le,smul_eq_mul]
  have hf : (amp (E:=E) ell)^2 * ell ^ (Module.finrank ℝ E) = 1 := by
    rw [amp,← Real.rpow_natCast,← Real.rpow_mul h.le,← Real.rpow_natCast,← Real.rpow_add h]
    norm_num
  rw [← mul_assoc,hf,one_mul]

theorem qMass_dilate (f : E→ℝ) {ell al : ℝ} (h : 0<ell) (ha : 0<al) :
    let p := 2*al/(1+al)
    qMass μ p (dilate ell f) =
      ell^((Module.finrank ℝ E:ℝ)/(1+al))*qMass μ p f := by
  let p := 2*al/(1+al)
  change qMass μ p (dilate ell f)=_
  unfold qMass dilate
  simp_rw [abs_mul,abs_of_pos (amp_pos h),Real.mul_rpow (amp_pos h).le (abs_nonneg _),
    integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg μ (fun x => |f x|^p) h.le,smul_eq_mul,← mul_assoc,amp,
    ← Real.rpow_mul h.le,← Real.rpow_natCast,← Real.rpow_add h]
  congr 2
  dsimp [p]
  field_simp
  ring

theorem fderiv_dilate {f : E→ℝ} (hf : Differentiable ℝ f) (ell : ℝ) (x : E) :
    fderiv ℝ (dilate ell f) x =
      (amp (E:=E) ell * ell⁻¹) • fderiv ℝ f (ell⁻¹ • x) := by
  have hd : Differentiable ℝ (fun x : E => ell⁻¹ • x) :=
    ((contDiff_const_smul _ : ContDiff ℝ 1 _).differentiable (by norm_num))
  unfold dilate
  change fderiv ℝ ((amp (E:=E) ell) • fun y : E => f (ell⁻¹ • y)) x = _
  rw [fderiv_const_smul_of_field]
  simp only [Pi.smul_apply]
  rw [fderiv_comp_smul,smul_smul]

theorem kinetic_dilate (B : E→L[ℝ] E) {f : E→ℝ} (hf : Differentiable ℝ f)
    {ell : ℝ} (h : 0<ell) :
    kinetic μ B (dilate ell f)=ell⁻¹^2 * kinetic μ B f := by
  unfold kinetic
  simp_rw [fderiv_dilate hf,ContinuousLinearMap.smul_comp,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (amp_pos h) (inv_pos.mpr h)),mul_pow,integral_const_mul]
  have hJ : (∫ x, ‖(fderiv ℝ f (ell⁻¹ • x)).comp B‖^2 ∂μ) =
      ell ^ (Module.finrank ℝ E) * ∫ x, ‖(fderiv ℝ f x).comp B‖^2 ∂μ := by
    exact Measure.integral_comp_inv_smul_of_nonneg μ (fun x => ‖(fderiv ℝ f x).comp B‖^2) h.le
  rw [hJ]
  have hf' : (amp (E:=E) ell)^2 * ell ^ (Module.finrank ℝ E) = 1 := by
    rw [amp,← Real.rpow_natCast,← Real.rpow_mul h.le,← Real.rpow_natCast,← Real.rpow_add h]
    norm_num
  calc
    _ = (amp (E:=E) ell)^2 * ell ^ (Module.finrank ℝ E) *
      (ell⁻¹^2 * ∫ x, ‖(fderiv ℝ f x).comp B‖^2 ∂μ) := by ring
    _ = _ := by rw [hf',one_mul]

noncomputable def dilateTest (f : Test μ) (ell : ℝ) (h : 0<ell) : Test μ := by
  refine ⟨dilate ell f.f,?_,?_,?_,?_⟩
  · exact contDiff_const.mul (f.smooth.comp (contDiff_const.smul contDiff_id))
  · let A : E ≃ₜ E := Homeomorph.smul (Units.mk0 ell⁻¹ (inv_ne_zero h.ne'))
    exact (f.compact.comp_homeomorph A).mul_left
  · intro x
    exact mul_nonneg (amp_pos h).le (f.nonnegative _)
  · rw [mass_dilate μ _ h,f.normalized]

theorem qMass_nonneg (p : ℝ) (f : E→ℝ) : 0≤qMass μ p f := by
  apply integral_nonneg
  intro x
  exact Real.rpow_nonneg (abs_nonneg _) _

theorem kinetic_nonneg (B : E→L[ℝ] E) (f : E→ℝ) : 0≤kinetic μ B f := by
  apply integral_nonneg
  intro x
  positivity

theorem test_nonempty : Nonempty (Test μ) := by
  let G : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  have hz : G 0=1 := G.one_of_mem_closedBall (by simp [G])
  have hn : 0<mass μ G := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0) (G.continuous.pow 2) (G.hasCompactSupport.comp_left (g := fun r : ℝ => r^2) (by simp))
    · intro x; positivity
    · simp [hz]
  let c := (Real.sqrt (mass μ G))⁻¹
  refine ⟨⟨fun x => c*G x,contDiff_const.mul G.contDiff,G.hasCompactSupport.mul_left,?_,?_⟩⟩
  · intro x; exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (G.nonneg' x)
  · unfold mass
    simp_rw [mul_pow,integral_const_mul]
    change c^2 * mass μ G=1
    rw [show c^2 = (mass μ G)⁻¹ by
      dsimp [c]
      rw [inv_pow,Real.sq_sqrt hn.le],inv_mul_cancel₀ hn.ne']

theorem test_kinetic_pos [Nontrivial E] (B : E ≃L[ℝ] E) (f : Test μ) :
    0 < kinetic μ B.toContinuousLinearMap f.f := by
  have hd := f.smooth.differentiable (by simp : (1:WithTop ℕ∞)≤(↑(⊤:ℕ∞) : WithTop ℕ∞))
  let q (x : E) : ℝ := ‖(fderiv ℝ f.f x).comp B.toContinuousLinearMap‖^2
  have hq : Continuous q := by
    have hW := f.smooth.continuous_fderiv (by simp : (1:WithTop ℕ∞)≤(↑(⊤:ℕ∞) : WithTop ℕ∞))
    have hop : Continuous (fun w : E →L[ℝ] ℝ => w.comp B.toContinuousLinearMap) := by fun_prop
    exact (hop.comp hW).norm.pow 2
  have hqs : HasCompactSupport q := by
    apply (f.compact.fderiv (𝕜:=ℝ)).comp_left (g := fun w : E→L[ℝ] ℝ => ‖w.comp B.toContinuousLinearMap‖^2)
    simp
  by_contra! h
  have hq0 (x : E) : q x =0 := by
    by_contra! hq'
    apply not_lt_of_ge h
    exact hq.integral_pos_of_hasCompactSupport_nonneg_nonzero hqs (fun y => sq_nonneg _) hq'
  have hz (x : E) : fderiv ℝ f.f x = 0 := by
    have hx := hq0 x
    have hC : (fderiv ℝ f.f x).comp B.toContinuousLinearMap=0 := by simpa [q,pow_eq_zero_iff] using hx
    ext y
    have hh := congrArg (fun w : E →L[ℝ] ℝ => w (B.symm y)) hC
    change (fderiv ℝ f.f x) (B (B.symm y))=0 at hh
    simpa using hh
  have hconst := is_const_of_fderiv_eq_zero hd hz
  have hzero : f.f 0=0 := by
    by_contra h'
    have hs : tsupport f.f = univ := by
      rw [tsupport,show Function.support f.f = univ by
        ext x; simp [Function.mem_support,hconst x 0,h']]
      exact closure_univ
    have hc := f.compact
    unfold HasCompactSupport at hc
    rw [hs] at hc
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace E)) (isCompact_univ_iff.mp hc)
  have z : f.f = 0 := by ext x; exact (hconst x 0).trans hzero
  have hn := f.normalized
  rw [z,mass] at hn
  simp at hn

noncomputable def split (β al : ℝ) : ℝ := β/(β+al)
noncomputable def gauge (β al x : ℝ) : ℝ := x^β * (1-x)^al
noncomputable def qPower (al : ℝ) (f : E→ℝ) : ℝ :=
  (qMass μ (2*al/(1+al)) f)^(al+1)

theorem split_pos {β al : ℝ} (hβ : 0<β) (ha : 0<al) : 0<split β al := div_pos hβ (add_pos hβ ha)
theorem split_lt_one {β al : ℝ} (hβ : 0<β) (ha : 0<al) : split β al<1 :=
  (div_lt_one (add_pos hβ ha)).mpr (lt_add_of_pos_right _ ha)

theorem gauge_pos {β al x : ℝ} (hx : 0<x) (hx' : x<1) : 0<gauge β al x := by
  unfold gauge
  exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (sub_pos.mpr hx') _)

theorem split_max_gauge {β al x : ℝ} (hβ : 0<β) (ha : 0<al) (hx : 0<x) (hx' : x<1) :
    gauge β al x ≤ gauge β al (split β al) := by
  let u := split β al
  have hu := split_pos hβ ha
  have hu' : u<1 := split_lt_one hβ ha
  have h1u : 0<1-u := sub_pos.mpr hu'
  have h1x : 0<1-x := sub_pos.mpr hx'
  have hh := Real.geom_mean_le_arith_mean2_weighted hu.le h1u.le
    (div_nonneg hx.le hu.le) (div_nonneg h1x.le h1u.le) (show u+(1-u)=1 by ring)
  have hsum : u*(x/u)+(1-u)*((1-x)/(1-u)) = 1 := by
    rw [← mul_div_assoc,mul_div_cancel_left₀ x (show u≠0 from hu.ne'),
      ← mul_div_assoc,mul_div_cancel_left₀ (1-x) h1u.ne']
    ring
  rw [hsum] at hh
  have hs : (β+al)>0 := by positivity
  have h1 : u*(β+al)=β := by dsimp [u,split]; field_simp
  have h2 : (1-u)*(β+al)=al := by linarith only [h1,show (1-u)*(β+al)=β+al-u*(β+al) by ring]
  have hp := Real.rpow_le_rpow (show 0≤(x/u)^u*((1-x)/(1-u))^(1-u) by positivity) hh hs.le
  rw [Real.one_rpow,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity),h1,h2,Real.div_rpow hx.le hu.le,Real.div_rpow h1x.le h1u.le] at hp
  rw [div_mul_div_comm] at hp
  change gauge β al x / gauge β al (split β al) ≤ 1 at hp
  exact (div_le_one (gauge_pos hu hu')).mp hp

theorem exact_gauge_constant {β al : ℝ} (hβ : 0<β) (ha : 0<al) :
    (gauge β al (split β al))⁻¹ = ((β+al)/β)^β*((β+al)/al)^al := by
  have hs : 0<β+al := by positivity
  have h : 1-split β al=al/(β+al) := by unfold split; field_simp; ring
  rw [gauge,h,split,mul_inv,← Real.inv_rpow (by positivity),← Real.inv_rpow (by positivity)]
  rw [inv_div,inv_div]

theorem qPower_dilate (f : E→ℝ) {ell al : ℝ} (h : 0<ell) (ha : 0<al) :
    qPower μ al (dilate ell f) = ell^(Module.finrank ℝ E) * qPower μ al f := by
  unfold qPower
  rw [qMass_dilate μ f h ha,Real.mul_rpow (by positivity) (qMass_nonneg _ _ _),
    ← Real.rpow_mul h.le,← Real.rpow_natCast]
  congr 2
  field_simp
  ring

noncomputable def scaleValue (B : E→L[ℝ] E) (al : ℝ) (f : E→ℝ) : ℝ :=
  (kinetic μ B f)^((Module.finrank ℝ E:ℝ)/2)*qPower μ al f

theorem scaleValue_dilate (B : E→L[ℝ] E) {f : E→ℝ} (hf : Differentiable ℝ f)
    {ell al : ℝ} (h : 0<ell) (ha : 0<al) :
    scaleValue μ B al (dilate ell f)=scaleValue μ B al f := by
  unfold scaleValue
  rw [kinetic_dilate μ B hf h,qPower_dilate μ f h ha,
    Real.mul_rpow (sq_nonneg _) (kinetic_nonneg μ _ _),
    ← Real.rpow_natCast,← Real.rpow_mul (inv_nonneg.2 h.le),
    show ((2:ℕ):ℝ)*((Module.finrank ℝ E:ℝ)/2)=(Module.finrank ℝ E:ℝ) by simp; ring,
    Real.inv_rpow h.le, ← Real.rpow_natCast]
  have hpos := Real.rpow_pos_of_pos h (Module.finrank ℝ E:ℝ)
  field_simp

noncomputable def chosenScale (β al k : ℝ) : ℝ := Real.sqrt (k/split β al)

theorem calibrated_kinetic {β al : ℝ} (hβ : 0<β) (ha : 0<al) (B : E ≃L[ℝ] E)
    {f : E→ℝ} (hf : Differentiable ℝ f) (hK : 0<kinetic μ B.toContinuousLinearMap f) :
    let ell := chosenScale β al (kinetic μ B.toContinuousLinearMap f)
    0<ell ∧ kinetic μ B.toContinuousLinearMap (dilate ell f)=split β al := by
  let k := kinetic μ B.toContinuousLinearMap f
  let ell := chosenScale β al k
  have hh := div_pos hK (split_pos hβ ha)
  have h : 0<ell := Real.sqrt_pos.2 hh
  refine ⟨h,?_⟩
  rw [kinetic_dilate μ B.toContinuousLinearMap hf h,inv_pow]
  change ((Real.sqrt (k/split β al))^2)⁻¹ * k=_
  rw [Real.sq_sqrt hh.le,inv_div]
  field_simp [hK.ne'] <;> rfl

noncomputable def budgetValue (B : E→L[ℝ] E) (al : ℝ) (f : E→ℝ) : ℝ :=
  qPower μ al f / (1-kinetic μ B f)^al

def feasible (B : E→L[ℝ] E) (f : Test μ) : Prop := kinetic μ B f.f < 1

theorem budget_nonneg (B : E→L[ℝ] E) (al : ℝ) (f : E→ℝ) (h : kinetic μ B f≤1) :
    0≤budgetValue μ B al f := by
  unfold budgetValue qPower
  refine div_nonneg (Real.rpow_nonneg (qMass_nonneg _ _ _) _) ?_
  exact Real.rpow_nonneg (sub_nonneg.mpr h) _

theorem scaleValue_nonneg (B : E→L[ℝ] E) (al : ℝ) (f : E→ℝ) :
    0≤scaleValue μ B al f :=
  mul_nonneg (Real.rpow_nonneg (kinetic_nonneg _ _ _) _)
    (Real.rpow_nonneg (qMass_nonneg _ _ _) _)

theorem budget_scale_identity {B : E→L[ℝ] E} {al : ℝ} {f : Test μ}
    (h : feasible μ B f) :
    gauge ((Module.finrank ℝ E:ℝ)/2) al (kinetic μ B f.f) * budgetValue μ B al f.f =
      scaleValue μ B al f.f := by
  have hP : 0 < (1-kinetic μ B f.f)^al := Real.rpow_pos_of_pos (sub_pos.mpr h) _
  unfold gauge budgetValue scaleValue
  field_simp

theorem actual_smooth_core_variational_rate [Nontrivial E] (B : E ≃L[ℝ] E)
    (al : ℝ) (ha : 0<al) :
    let β := (Module.finrank ℝ E:ℝ)/2
    sInf ((fun f : Test μ => budgetValue μ B.toContinuousLinearMap al f.f) '' {f | feasible μ B.toContinuousLinearMap f}) =
      ((β+al)/β)^β * ((β+al)/al)^al *
        sInf (Set.range (fun f : Test μ => scaleValue μ B.toContinuousLinearMap al f.f)) := by
  let β := (Module.finrank ℝ E:ℝ)/2
  let A := B.toContinuousLinearMap
  let k (f : Test μ) := kinetic μ A f.f
  let s (f : Test μ) := scaleValue μ A al f.f
  let v (f : Test μ) := budgetValue μ A al f.f
  let g := gauge β al (split β al)
  let V : Set ℝ := v '' {f | k f < 1}
  let S : Set ℝ := Set.range s
  change sInf V = _ * _ * sInf S
  have hd : 0<Module.finrank ℝ E := Module.finrank_pos
  have hβ : 0<β := by dsimp [β]; positivity
  have hG : 0<g := gauge_pos (split_pos hβ ha) (split_lt_one hβ ha)
  have hK (f : Test μ) : 0<k f := test_kinetic_pos μ B f
  have hS : S.Nonempty := (test_nonempty μ).elim (fun f => ⟨s f,f,rfl⟩)
  have hSB : BddBelow S := ⟨0,by rintro _ ⟨f,rfl⟩; exact scaleValue_nonneg μ _ _ _⟩
  have hVB : BddBelow V := ⟨0,by rintro _ ⟨f,hf,rfl⟩; exact budget_nonneg μ _ _ _ (le_of_lt (show k f<1 from hf))⟩
  have calibration (f : Test μ) : ∃ f' : Test μ, k f' = split β al ∧ s f'=s f := by
    have hf := f.smooth.differentiable (by simp : (1:WithTop ℕ∞)≤(↑(⊤:ℕ∞) : WithTop ℕ∞))
    obtain ⟨hl,hlk⟩ := calibrated_kinetic μ hβ ha B hf (hK f)
    let ell := chosenScale β al (k f)
    exact ⟨dilateTest μ f ell hl,hlk,scaleValue_dilate μ A hf hl ha⟩
  have hV : V.Nonempty := (test_nonempty μ).elim fun f => by
    obtain ⟨f',h,hs⟩ := calibration f
    exact ⟨v f',f',by simpa [h] using split_lt_one hβ ha,rfl⟩
  have h1 : sInf S ≤ g*sInf V := by
    rw [mul_comm g (sInf V),← div_le_iff₀ hG]
    apply le_csInf hV
    rintro _ ⟨f,hf,rfl⟩
    have hf' : k f < 1 := hf
    have hle := csInf_le hSB (show s f ∈ S from ⟨f,rfl⟩)
    have hh := split_max_gauge hβ ha (hK f) hf'
    have hss : gauge β al (k f) * v f = s f := budget_scale_identity μ hf'
    have ht := mul_le_mul_of_nonneg_right hh (budget_nonneg μ A al f.f hf'.le)
    change gauge β al (k f) * v f ≤ g*v f at ht
    rw [hss] at ht
    rw [div_le_iff₀ hG,mul_comm (v f) g]
    exact hle.trans ht
  have h2 : g*sInf V ≤ sInf S := by
    apply le_csInf hS
    rintro _ ⟨f,rfl⟩
    obtain ⟨f',hk',hs'⟩ := calibration f
    have hf' : k f' < 1 := hk' ▸ split_lt_one hβ ha
    have hv := csInf_le hVB (show v f' ∈ V from ⟨f',hf',rfl⟩)
    have hh : gauge β al (k f') * v f' = s f' := budget_scale_identity μ hf'
    rw [hk',hs'] at hh
    exact (mul_le_mul_of_nonneg_left hv hG.le).trans_eq hh
  have he := le_antisymm h2 h1
  rw [← exact_gauge_constant hβ ha]
  change sInf V = g⁻¹ * sInf S
  rw [← he,← mul_assoc,inv_mul_cancel₀ hG.ne',one_mul]

noncomputable def jac (B : E ≃L[ℝ] E) : ℝ := |LinearMap.det B.toLinearEquiv.toLinearMap|
noncomputable def jacAmp (B : E ≃L[ℝ] E) : ℝ := (jac B)^(-(1/2):ℝ)
noncomputable def linearChange (B : E ≃L[ℝ] E) (f : E→ℝ) (x : E) : ℝ :=
  jacAmp B * f (B.symm x)

theorem det_ne_zero (B : E ≃L[ℝ] E) :
    LinearMap.det B.toLinearEquiv.toLinearMap ≠ 0 :=
  (LinearEquiv.coe_det B.toLinearEquiv) ▸ Units.ne_zero _

theorem jac_pos (B : E ≃L[ℝ] E) : 0<jac B := abs_pos.mpr (det_ne_zero B)

theorem jac_symm (B : E ≃L[ℝ] E) : jac B.symm=(jac B)⁻¹ := by
  unfold jac
  change |LinearMap.det B.toLinearEquiv.symm.toLinearMap|= _
  rw [← LinearEquiv.coe_inv_det B.toLinearEquiv,Units.val_inv_eq_inv_val,LinearEquiv.coe_det,abs_inv]

theorem jacAmp_pos (B : E ≃L[ℝ] E) : 0<jacAmp B := Real.rpow_pos_of_pos (jac_pos B) _

theorem jacAmp_sq (B : E ≃L[ℝ] E) : (jacAmp B)^2 * jac B=1 := by
  rw [jacAmp,← Real.rpow_natCast,← Real.rpow_mul (jac_pos B).le]
  norm_num
  rw [Real.rpow_neg_one,inv_mul_cancel₀ (jac_pos B).ne']

theorem integral_linear_change (B : E ≃L[ℝ] E) {f : E→ℝ} (hf : Measurable f) :
    (∫ x, f (B.symm x) ∂μ) = jac B * ∫ x, f x ∂μ := by
  have hμ := map_linearMap_addHaar_eq_smul_addHaar μ (det_ne_zero B.symm)
  rw [abs_inv] at hμ
  change μ.map B.symm = ENNReal.ofReal (jac B.symm)⁻¹ • μ at hμ
  rw [jac_symm,inv_inv] at hμ
  rw [← integral_map B.symm.continuous.measurable.aemeasurable hf.aestronglyMeasurable,hμ,
    integral_smul_measure,ENNReal.toReal_ofReal (jac_pos B).le,smul_eq_mul]

theorem mass_linear_change (B : E ≃L[ℝ] E) {f : E→ℝ} (hf : Measurable f) :
    mass μ (linearChange B f)=mass μ f := by
  unfold mass linearChange
  simp_rw [mul_pow]
  rw [integral_const_mul,integral_linear_change μ B (hf.pow_const _),← mul_assoc,jacAmp_sq,one_mul]

theorem fderiv_linear_change (B : E ≃L[ℝ] E) {f : E→ℝ} (hf : Differentiable ℝ f) (x : E) :
    (fderiv ℝ (linearChange B f) x).comp B.toContinuousLinearMap =
      jacAmp B • fderiv ℝ f (B.symm x) := by
  have H : HasFDerivAt (linearChange B f)
      (jacAmp B • ((fderiv ℝ f (B.symm x)).comp B.symm.toContinuousLinearMap)) x :=
    (((hf (B.symm x)).hasFDerivAt.comp x B.symm.toContinuousLinearMap.hasFDerivAt).const_smul (jacAmp B))
  rw [H.fderiv,ContinuousLinearMap.smul_comp]
  congr 1
  ext y
  simp

theorem kinetic_linear_change (B : E ≃L[ℝ] E) {f : E→ℝ} (hf : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f) :
    kinetic μ B.toContinuousLinearMap (linearChange B f) = kinetic μ (ContinuousLinearMap.id ℝ E) f := by
  have hd := hf.differentiable (by simp : (1:WithTop ℕ∞)≤(↑(⊤:ℕ∞) : WithTop ℕ∞))
  unfold kinetic
  simp_rw [fderiv_linear_change B hd,norm_smul,Real.norm_eq_abs,abs_of_pos (jacAmp_pos B),mul_pow,integral_const_mul]
  have hm : Measurable (fun x => ‖fderiv ℝ f x‖^2) := by
    exact ((hf.continuous_fderiv (by simp)).norm.pow 2).measurable
  rw [integral_linear_change μ B hm,← mul_assoc,jacAmp_sq,one_mul]
  simp

theorem qPower_linear_change (B : E ≃L[ℝ] E) {f : E→ℝ} (hf : Measurable f)
    {al : ℝ} (ha : 0<al) :
    qPower μ al (linearChange B f) = jac B * qPower μ al f := by
  let p := 2*al/(1+al)
  change (qMass μ p (linearChange B f))^(al+1)=jac B*(qMass μ p f)^(al+1)
  unfold qMass linearChange
  simp_rw [abs_mul,abs_of_pos (jacAmp_pos B),Real.mul_rpow (jacAmp_pos B).le (abs_nonneg _)]
  have hh : Measurable (fun x => |f x|^p) := by exact (continuous_abs.measurable.comp hf).pow_const _
  rw [integral_const_mul,integral_linear_change μ B hh,← mul_assoc]
  rw [show (∫ x, |f x|^p ∂μ) = qMass μ p f by rfl]
  rw [Real.mul_rpow (by
      exact mul_nonneg (Real.rpow_nonneg (jacAmp_pos B).le _) (jac_pos B).le) (qMass_nonneg _ _ _),jacAmp,
    ← Real.rpow_mul (jac_pos B).le]
  have ht : (jac B)^((-(1/2):ℝ)*p)*jac B = (jac B)^(1/(al+1)) := by
    conv_lhs => rw (occs := .pos [2]) [← Real.rpow_one (jac B)]
    rw [← Real.rpow_add (jac_pos B)]
    congr 1
    dsimp [p]
    field_simp <;> ring
  rw [ht,← Real.rpow_mul (jac_pos B).le]
  have hpos : 0<al+1 := by positivity
  rw [show (1/(al+1))*(al+1)=1 by field_simp,Real.rpow_one]

noncomputable def linearChangeTest (B : E ≃L[ℝ] E) (f : Test μ) : Test μ :=
  ⟨linearChange B f.f,contDiff_const.mul (f.smooth.comp B.symm.toContinuousLinearMap.contDiff),
    (f.compact.comp_homeomorph B.symm.toHomeomorph).mul_left,
    fun x => mul_nonneg (jacAmp_pos B).le (f.nonnegative _),
    (mass_linear_change μ B f.smooth.continuous.measurable).trans f.normalized⟩

theorem linearChange_surj (B : E ≃L[ℝ] E) : Function.Surjective (linearChangeTest μ B) := by
  intro f
  refine ⟨linearChangeTest μ B.symm f,?_⟩
  apply Test.ext
  funext x
  change jacAmp B*(jacAmp B.symm*f.f (B.symm.symm (B.symm x)))=f.f x
  rw [ContinuousLinearEquiv.symm_symm,B.apply_symm_apply,← mul_assoc]
  have hJ : jacAmp B*jacAmp B.symm=1 := by
    unfold jacAmp
    rw [jac_symm,Real.inv_rpow (jac_pos B).le]
    exact mul_inv_cancel₀ (jacAmp_pos B).ne'
  rw [hJ,one_mul]

theorem scaleValue_linear_change (B : E ≃L[ℝ] E) {f : Test μ} {al : ℝ} (ha : 0<al) :
    scaleValue μ B.toContinuousLinearMap al (linearChangeTest μ B f).f =
      jac B * scaleValue μ (ContinuousLinearMap.id ℝ E) al f.f := by
  change scaleValue μ B.toContinuousLinearMap al (linearChange B f.f)=_
  rw [scaleValue,kinetic_linear_change μ B f.smooth,qPower_linear_change μ B f.smooth.continuous.measurable ha,
    scaleValue]
  ring

theorem actual_smooth_core_anisotropy (B : E ≃L[ℝ] E) (al : ℝ) (ha : 0<al) :
    sInf (Set.range fun f : Test μ => scaleValue μ B.toContinuousLinearMap al f.f) =
      jac B * sInf (Set.range fun f : Test μ => scaleValue μ (ContinuousLinearMap.id ℝ E) al f.f) := by
  let A (f : Test μ) := scaleValue μ B.toContinuousLinearMap al f.f
  let S (f : Test μ) := scaleValue μ (ContinuousLinearMap.id ℝ E) al f.f
  have he : range A = (fun r => jac B*r) '' range S := by
    ext x
    constructor
    · rintro ⟨f,rfl⟩
      obtain ⟨g, hg⟩ := linearChange_surj μ B f
      refine ⟨S g,⟨g,rfl⟩,?_⟩
      exact (scaleValue_linear_change μ B (f:=g) ha).symm.trans (congrArg A hg)
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨linearChangeTest μ B f,scaleValue_linear_change μ B ha⟩
  change sInf (range A) = _
  rw [he]
  have hN : (range S).Nonempty := (test_nonempty μ).elim fun f => ⟨S f,f,rfl⟩
  have hB : BddBelow (range S) := ⟨0,by rintro _ ⟨f,rfl⟩; exact scaleValue_nonneg μ _ _ _⟩
  exact ((OrderIso.mulLeft₀ (jac B) (jac_pos B)).map_csInf' hN hB).symm


section PhysicalEnergy
local notation "⟪" x "," y "⟫" => @inner ℝ _ _ x y
open scoped InnerProductSpace

noncomputable def gradient (f : E→ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

noncomputable def physicalKinetic (D : E→L[ℝ] E) (f : E→ℝ) : ℝ :=
  ∫ x, ⟪D (gradient f x),gradient f x⟫ ∂μ

theorem physical_kinetic_factor (B : E ≃L[ℝ] E) (f : E→ℝ)
    (hB : ContinuousLinearMap.adjoint B.toContinuousLinearMap=B.toContinuousLinearMap)
    (D : E→L[ℝ] E) (hD : D=B.toContinuousLinearMap.comp B.toContinuousLinearMap) :
    physicalKinetic μ D f = kinetic μ B.toContinuousLinearMap f := by
  unfold physicalKinetic kinetic
  congr 1
  funext x
  let b := B.toContinuousLinearMap
  let g := gradient f x
  let d := InnerProductSpace.toDual ℝ E
  have hd : d (b g) = (fderiv ℝ f x).comp b := by
    ext y
    change ⟪b g,y⟫ = (fderiv ℝ f x) (b y)
    have hb : b.adjoint=b := hB
    calc
      ⟪b g,y⟫ = ⟪b.adjoint g,y⟫ := by rw [hb]
      _ = ⟪g,b y⟫ := b.adjoint_inner_left y g
      _ = _ := InnerProductSpace.toDual_symm_apply
  change ⟪D g,g⟫=‖(fderiv ℝ f x).comp b‖^2
  rw [← hd,d.norm_map]
  change ⟪D g,g⟫=‖b g‖^2
  rw [hD,ContinuousLinearMap.comp_apply,← real_inner_self_eq_norm_sq]
  exact ((congrArg (fun T : E→L[ℝ] E => ⟪T (b g),g⟫) hB).symm.trans (b.adjoint_inner_left g (b g)))

theorem physical_jac (B : E ≃L[ℝ] E) (D : E→L[ℝ] E)
    (hD : D=B.toContinuousLinearMap.comp B.toContinuousLinearMap) :
    jac B = Real.sqrt (LinearMap.det D.toLinearMap) := by
  unfold jac
  rw [hD]
  change |LinearMap.det B.toLinearEquiv.toLinearMap| =
    Real.sqrt (LinearMap.det (B.toLinearEquiv.toLinearMap.comp B.toLinearEquiv.toLinearMap))
  rw [LinearMap.det_comp,← sq,Real.sqrt_sq_eq_abs]

noncomputable def physicalBudget (D : E→L[ℝ] E) (al : ℝ) : Set ℝ :=
  (fun f : Test μ => qPower μ al f.f/(1-physicalKinetic μ D f.f)^al) ''
    {f | physicalKinetic μ D f.f < 1}

noncomputable def physicalScale (D : E→L[ℝ] E) (al : ℝ) : Set ℝ :=
  Set.range fun f : Test μ => (physicalKinetic μ D f.f)^((Module.finrank ℝ E:ℝ)/2)*qPower μ al f.f

/-- The smooth-core version of the paper's Eq. (4), for the actual gradient in the anisotropic tensor.
The supplied self-adjoint invertible square root is the usual positive definite factorization. -/
theorem physical_smooth_core_eq4 [Nontrivial E]
    (B : E ≃L[ℝ] E) (D : E→L[ℝ] E)
    (hB : ContinuousLinearMap.adjoint B.toContinuousLinearMap=B.toContinuousLinearMap)
    (hD : D=B.toContinuousLinearMap.comp B.toContinuousLinearMap)
    {al : ℝ} (ha : 0<al) (cornerWeight : ℝ) :
    let β := ((Module.finrank ℝ E:ℝ)/2)
    cornerWeight^(al+1) * sInf (physicalBudget μ D al) =
      cornerWeight^(al+1) * ((β+al)/β)^β * ((β+al)/al)^al *
        sInf (physicalScale μ D al) ∧
    sInf (physicalScale μ D al) =
      Real.sqrt (LinearMap.det D.toLinearMap) *
        sInf (Set.range fun f : Test μ => scaleValue μ (ContinuousLinearMap.id ℝ E) al f.f) := by
  have hp f := physical_kinetic_factor μ B f hB D hD
  let β := ((Module.finrank ℝ E:ℝ)/2)
  have hE := actual_smooth_core_variational_rate μ B al ha
  constructor
  · unfold physicalBudget physicalScale
    simp only [hp]
    change cornerWeight^(al+1) *
      sInf ((fun f : Test μ => budgetValue μ B.toContinuousLinearMap al f.f) '' {f | feasible μ B.toContinuousLinearMap f}) =
      _ * _ * _ * sInf (Set.range fun f : Test μ => scaleValue μ B.toContinuousLinearMap al f.f)
    rw [hE]
    ring
  · unfold physicalScale
    simp only [hp]
    rw [← physical_jac B D hD]
    exact actual_smooth_core_anisotropy μ B al ha

theorem positive_definite_square_root (D : E→L[ℝ] E)
    (hS : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫)
    (hP : ∀ x≠0, 0<⟪D x,x⟫) :
    ∃ B : E ≃L[ℝ] E, B.toContinuousLinearMap.adjoint=B.toContinuousLinearMap ∧
      D=B.toContinuousLinearMap.comp B.toContinuousLinearMap := by
  classical
  let n := Module.finrank ℝ E
  have hSym : D.toLinearMap.IsSymmetric := hS
  let b := hSym.eigenvectorBasis (n:=n) rfl
  let vals := hSym.eigenvalues (n:=n) rfl
  have hunit (i : Fin n) : ‖b i‖=1 := b.orthonormal.norm_eq_one i
  have hpos (i : Fin n) : 0<vals i := by
    have hh : D (b i)=vals i • b i := hSym.apply_eigenvectorBasis rfl i
    have hn : b i ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; norm_num)
    have hp := hP (b i) hn
    rw [hh,real_inner_smul_left,real_inner_self_eq_norm_sq,hunit] at hp
    simpa using hp
  let s (i : Fin n) := Real.sqrt (vals i)
  have hs (i : Fin n) : 0<s i := Real.sqrt_pos.2 (hpos i)
  let L : E→ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => s i • b i)
  let Linv : E→ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => (s i)⁻¹ • b i)
  have hL (i : Fin n) : L (b i) = s i • b i := b.toBasis.constr_basis _ _ i
  have hLi (i : Fin n) : Linv (b i) = (s i)⁻¹ • b i := b.toBasis.constr_basis _ _ i
  have h₁ : L.comp Linv=LinearMap.id := by
    apply b.toBasis.ext
    intro i
    change L (Linv (b i)) = b i
    rw [hLi,map_smul,hL,smul_smul,inv_mul_cancel₀ (hs i).ne',one_smul]
  have h₂ : Linv.comp L=LinearMap.id := by
    apply b.toBasis.ext
    intro i
    change Linv (L (b i)) = b i
    rw [hL,map_smul,hLi,smul_smul,mul_inv_cancel₀ (hs i).ne',one_smul]
  let B := (LinearEquiv.ofLinear L Linv h₁ h₂).toContinuousLinearEquiv
  have hbcoef (y : E) (i : Fin n) : ⟪b i,L y⟫=s i*⟪b i,y⟫ := by
    nth_rw 1 [← b.sum_repr y]
    rw [_root_.map_sum,inner_sum]
    simp_rw [map_smul,hL,smul_smul,real_inner_smul_right]
    rw [Finset.sum_eq_single i]
    · have hh : ⟪b i,b i⟫ = 1 := by simp [real_inner_self_eq_norm_sq,hunit]
      rw [hh,mul_one,b.repr_apply_apply]
      ring
    · intro j _ hj
      have hzero : ⟪b i,b j⟫=0 := b.orthonormal.inner_eq_zero (Ne.symm hj)
      rw [hzero,mul_zero]
    · simp
  refine ⟨B,?_,?_⟩
  · apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    apply ext_inner_right ℝ
    intro y
    change ⟪B.toContinuousLinearMap.adjoint (b i),y⟫=⟪L (b i),y⟫
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪b i,L y⟫=⟪L (b i),y⟫
    rw [hbcoef,hL,real_inner_smul_left]
  · apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change D (b i) = L (L (b i))
    rw [show D (b i)=vals i • b i from hSym.apply_eigenvectorBasis rfl i,hL,map_smul,hL,smul_smul]
    have hh : s i * s i = vals i := by rw [← sq,Real.sq_sqrt (hpos i).le]
    rw [hh]

theorem actual_positive_definite_smooth_core_eq4 [Nontrivial E]
    (D : E→L[ℝ] E) (hS : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫) (hP : ∀ x≠0, 0<⟪D x,x⟫)
    {al : ℝ} (ha : 0<al) (cornerWeight : ℝ) :
    let β := ((Module.finrank ℝ E:ℝ)/2)
    cornerWeight^(al+1) * sInf (physicalBudget μ D al) =
      cornerWeight^(al+1) * ((β+al)/β)^β * ((β+al)/al)^al *
        sInf (physicalScale μ D al) ∧
    sInf (physicalScale μ D al) =
      Real.sqrt (LinearMap.det D.toLinearMap) *
        sInf (Set.range fun f : Test μ => scaleValue μ (ContinuousLinearMap.id ℝ E) al f.f) := by
  obtain ⟨B,hB,hD⟩ := positive_definite_square_root D hS hP
  exact physical_smooth_core_eq4 μ B D hB hD ha cornerWeight


end PhysicalEnergy

end LifshitzVariational
