import SloshingHeight
import SloshingPower
import SloshingTrace
import SloshingExhaustion
import SloshingInitial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Dimension.Finite

open MeasureTheory Set Filter
open scoped Topology
namespace SloshingContact
set_option maxHeartbeats 180000


def HalfLp (g : ℝ → ℝ) (r : ℝ) : Prop :=
  IntegrableOn (fun t => |g (-t)| ^ r) (Ioi (0:ℝ))

noncomputable def flux (b a : ℝ → ℝ) (lam : ℝ) : ℝ → ℝ :=
  (Iio (0:ℝ)).indicator (fun t => lam * heightWeight b t * a t)

theorem contact_weight_tendsto (b a : ℝ → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hw : ∀ x < 0, 0 ≤ heightWeight b x)
    (hh : PowerNear (fun r => heightWeight b (-r)) (θ-1))
    (ha : PowerNear (fun r => a (-r)) (1/2)) :
    Tendsto (fun x => heightWeight b x * a x^2) (𝓝[<] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hCw⟩ := hh
  obtain ⟨E,hE,hEa⟩ := ha
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using
      (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 0)
  have hP : Tendsto (fun x : ℝ => C*E^2 * (-x)^θ) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => t^θ) (𝓝 0) (𝓝 ((0:ℝ)^θ)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hθ.le)).tendsto
    simpa [Real.zero_rpow hθ.ne'] using ((hc.comp hneg).const_mul (C*E^2))
  apply squeeze_zero' ?_ ?_ hP
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (hw t ht) (sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hneg.eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))]
      with x hx hx'
    have hx0 : x < 0 := hx
    have hr : 0 < -x := neg_pos.mpr hx0
    have hm : -x ∈ Ioo (0:ℝ) 1 := ⟨hr,hx'⟩
    have hwx : heightWeight b x ≤ C * (-x)^(θ-1) := by
      simpa only [neg_neg, abs_of_nonneg (hw x hx0)] using hCw _ hm
    have hax : |a x| ≤ E * (-x)^(1/2 : ℝ) := by simpa only [neg_neg] using hEa _ hm
    calc
      _ ≤ (C * (-x)^(θ-1)) * (E * (-x)^(1/2 : ℝ))^2 := by
        apply mul_le_mul hwx _ (sq_nonneg _) (by positivity)
        rw [← sq_abs (a x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hax 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hr.le]
        norm_num
        rw [show θ = θ-1+1 by ring, Real.rpow_add hr, Real.rpow_one]
        ring

theorem actual_height_trace_FTC (b a aPrime : ℝ → ℝ) (lam : ℝ)
    (hlam : 0 < lam) (hb : Measurable b)
    (hB : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B)
    (hpos : 0 < heightMeasure (Function.support b))
    (ha : Continuous a)
    (haDiff : ∀ x < 0, HasDerivAt a (aPrime x) x)
    (haPrime : ContinuousOn aPrime (Iio 0))
    (l r : ℝ) (hlr : l < r) (hr0 : r < 0) :
    (∫ t in Ioc l r, heightSlope b t * a t^2) =
      heightWeight b r * a r^2 - heightWeight b l * a l^2 -
      (2/lam) * ∫ t in Ioc l r, flux b a lam t * aPrime t := by
  have hs : uIcc l r ⊆ Iio (0:ℝ) := by
    rw [uIcc_of_le hlr.le]
    exact fun t ht => ht.2.trans_lt hr0
  have hw : ContinuousOn (heightWeight b) (Iio 0) := by
    intro t ht
    exact ((height_deriv_positive b hb hB hpos ht).2.2.1.continuousAt).continuousWithinAt
  have hDC : ContinuousOn (heightSlope b) (Iio 0) := fun t ht =>
    (height_deriv_positive b hb hB hpos ht).2.2.2.continuousWithinAt
  let U := fun t => heightSlope b t * a t^2
  let V := fun t => heightWeight b t * (2 * a t * aPrime t)
  have hU : IntervalIntegrable U volume l r :=
    ((hDC.mono hs).mul (ha.continuousOn.pow 2)).intervalIntegrable
  have hV : IntervalIntegrable V volume l r :=
    ((hw.mono hs).mul ((continuous_const.mul ha).continuousOn.mul (haPrime.mono hs))).intervalIntegrable
  have hderiv (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun t => heightWeight b t * a t^2) (U t+V t) t := by
    convert ((height_deriv_positive b hb hB hpos (hs ht)).2.2.1.mul ((haDiff t (hs ht)).pow 2)) using 1
    dsimp [U,V,heightSlope]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hU.add hV)
  rw [intervalIntegral.integral_add hU hV] at H
  have hi : (∫ t in l..r, V t) = (2/lam) * ∫ t in Ioc l r, flux b a lam t * aPrime t := by
    rw [intervalIntegral.integral_of_le hlr.le, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 := ht.2.trans_lt hr0
    simp only [V, flux, indicator_of_mem (show t ∈ Iio (0:ℝ) from ht0)]
    field_simp
  rw [hi, intervalIntegral.integral_of_le hlr.le] at H
  linarith

theorem physical_heightWeight_measurable (b : ℝ → ℝ) (hb : Measurable b) :
    Measurable (heightWeight b) := by
  have hm : Measurable (fun p : ℝ × ℝ => (b p.2 / Real.pi) / (p.2-p.1)^2) :=
    ((hb.comp measurable_snd).div_const _).div ((measurable_snd.sub measurable_fst).pow_const _)
  letI : SFinite heightMeasure := by unfold heightMeasure; infer_instance

  exact (hm.stronglyMeasurable.integral_prod_right' (ν := heightMeasure)).measurable

theorem physical_flux_start_and_far
    (b a : ℝ → ℝ) (lam θ : ℝ) (hlam : 0 < lam) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hb : Measurable b) (ha : Measurable a)
    (hB : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B)
    (hpos : 0 < heightMeasure (Function.support b))
    (hbnd : PowerNear (fun r => heightWeight b (-r)) (θ-1))
    (hLength : IntegrableOn (heightWeight b) (Iio (0:ℝ)))
    (hMass : IntegrableOn (fun x => heightWeight b x * a x^2) (Iio (0:ℝ))) :
    IntegrableOn (fun t => |flux b a lam (-t)|) (Ici (1:ℝ)) ∧
    IntegrableOn (fun t => |flux b a lam (-t)|^(2:ℕ)) (Ici (1:ℝ)) ∧
    (∃ q : ℝ, 1 < q ∧ q < 2 ∧ HalfLp (flux b a lam) q) := by
  let w := fun t : ℝ => heightWeight b (-t)
  let z := fun t : ℝ => a (-t)
  have hMe : Measurable w := (physical_heightWeight_measurable b hb).comp measurable_neg
  have hMa : Measurable z := ha.comp measurable_neg
  have hpos' (t : ℝ) (ht : 0 < t) : 0 < w t :=
    (height_deriv_positive b hb hB hpos (neg_lt_zero.mpr ht)).1

  have hmon : StrictMonoOn (heightWeight b) (Iio 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio _)
    · exact fun x hx => (height_deriv_positive b hb hB hpos hx).2.2.1.continuousAt.continuousWithinAt
    · rw [isOpen_Iio.interior_eq]
      intro x hx
      obtain ⟨_,hs,hd,_⟩ := height_deriv_positive b hb hB hpos hx
      rwa [hd.deriv]

  have hK (t : ℝ) (ht : 1 ≤ t) : w t ≤ w 1 := by
    have hneg : -t < 0 := by linarith
    exact hmon.monotoneOn hneg (by norm_num : (-1:ℝ)<0) (neg_le_neg ht)

  have hi : IntegrableOn w (Ioi (0:ℝ)) := by simpa only [w] using reflected_integrable hLength

  have hm : IntegrableOn (fun t => w t*z t^2) (Ioi (0:ℝ)) := by simpa only [w,z] using reflected_integrable hMass

  have hSub : Ici (1:ℝ) ⊆ Ioi 0 := fun x hx => (zero_lt_one : (0:ℝ)<1).trans_le (show 1≤x from hx)

  obtain ⟨hf1,hf2⟩ := physical_far_flux z w lam (w 1) hlam hMa hMe
    (fun t ht => ⟨(hpos' t (zero_lt_one.trans_le ht)).le,hK t ht⟩)
    (hi.mono_set hSub) (hm.mono_set hSub)
  have hEq (t : ℝ) (ht : 0 < t) : flux b a lam (-t) = lam*w t*z t :=
    indicator_of_mem (show -t ∈ Iio (0:ℝ) from neg_lt_zero.mpr ht) _

  refine ⟨hf1.congr_fun (fun t ht => by rw [hEq t (hSub ht)]) measurableSet_Ici,
    hf2.congr_fun (fun t ht => by rw [hEq t (hSub ht)]) measurableSet_Ici, ?_⟩
  obtain ⟨p,hp,hWp⟩ := contact_weight_integrable_power w hMe hθ hθ1 hpos' hK hi hbnd
  obtain ⟨h1,h2,hI⟩ := physical_initial_flux_integrable z w lam p hlam hp hMa hMe hpos' hWp hm
  exact ⟨2*p/(p+1),h1,h2,hI.congr_fun (fun t ht => by rw [hEq t ht]) measurableSet_Ioi⟩

theorem actual_contact_zero_forces_zero_trace
    (b a aPrime : ℝ → ℝ) (lam θ : ℝ) (hlam : 0 < lam)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hb : Measurable b)
    (hB : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B)
    (hpos : 0 < heightMeasure (Function.support b))
    -- Classical corner Hölder estimate and its bounded continuation along the trace.
    (hCorner : ∃ C ≥ 0, ∀ t > 0, 0 ≤ b t ∧ b t ≤ C * t ^ θ)
    (ha : Continuous a) (ha0 : a 0 = 0)
    (hMass : IntegrableOn (fun t => heightWeight b t * a t ^ 2) (Iio 0))
    (hLength : IntegrableOn (heightWeight b) (Iio (0:ℝ)))
    (hSobolev : ∀ r : ℝ, 1 < r → r ≤ 2 → HalfLp (flux b a lam) r →
      PowerNear (fun t => a (-t) - a 0) (1-1/r))
    (hSkew : HalfLp (flux b a lam) 2 →
      Integrable (fun x => flux b a lam x * aPrime x) ∧
      (∫ x, flux b a lam x * aPrime x) = 0)
    (haDiff : ∀ x < 0, HasDerivAt a (aPrime x) x)
    (haPrime : ContinuousOn aPrime (Iio 0)) :
    ∀ t < 0, a t = 0 := by
  obtain ⟨C,hC,hCw⟩ := hCorner
  have hp x (hx : x < 0) : 0 < heightWeight b x :=
    (height_deriv_positive b hb hB hpos hx).1
  have hd x (hx : x < 0) : 0 < heightSlope b x :=
    (height_deriv_positive b hb hB hpos hx).2.1
  let K := (C/Real.pi) * (∫ s, scaledKernel θ s ∂heightMeasure)
  have hbnd : PowerNear (fun r => heightWeight b (-r)) (θ-1) := by
    refine ⟨max 0 K, le_max_left _ _, fun r hr => ?_⟩
    have hr0 := hr.1
    rw [abs_of_pos (hp _ (neg_lt_zero.mpr hr0))]
    exact (physical_weight_bound b hb θ C r hr0 hC (by linarith) hθ1 hCw).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 K) (by positivity))
  have hm : PowerNear (fun r => lam * heightWeight b (-r)) (θ-1) := by
    obtain ⟨M,hM,hh⟩ := hbnd
    refine ⟨lam*M, by positivity, fun r hr => ?_⟩
    rw [abs_mul, abs_of_pos hlam, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh r hr) hlam.le
  obtain ⟨hFar₁,hFar₂,q,hq,hq2,hqI⟩ := physical_flux_start_and_far b a lam θ hlam hθ hθ1
    hb ha.measurable hB hpos hbnd hLength hMass
  have hMeas : Measurable (flux b a lam) :=
    ((((physical_heightWeight_measurable b hb).const_mul lam).mul ha.measurable).indicator measurableSet_Iio)
  let γ := 1-1/q
  have hq0 : 0 < q := by linarith
  have hγ : 0 < γ := by
    dsimp [γ]
    have h1 : 1/q < 1 := (div_lt_iff₀ hq0).2 (by linarith)
    linarith
  have hγ2 : γ ≤ 1/2 := by
    dsimp [γ]
    have h1 : (1/2 : ℝ) ≤ 1/q := (le_div_iff₀ hq0).2 (by linarith)
    linarith
  have hSob' (r : ℝ) (hr : 1 < r) (hr2 : r ≤ 2) (hrI : HalfLp (flux b a lam) r) : PowerNear (fun t => a (-t)) (1-1/r) := by
    simpa only [ha0, sub_zero] using hSobolev r hr hr2 hrI
  have haI : PowerNear (fun t => a (-t)) γ := hSob' q hq hq2.le hqI
  obtain ⟨haH,hg2⟩ := bootstrap_actual_trace
    (fun t => lam * heightWeight b (-t)) (fun t => a (-t)) (fun t => flux b a lam (-t))
    (hMeas.comp measurable_neg) hθ hγ hγ2 hm (fun t ht => by
      exact indicator_of_mem (show -t ∈ Iio (0:ℝ) from neg_lt_zero.mpr ht) _) hFar₁ hFar₂ haI hSob'
  have hLp : HalfLp (flux b a lam) 2 := by
    simpa [HalfLp, Real.rpow_ofNat] using hg2
  obtain ⟨hJI,hJz⟩ := hSkew hLp
  have hClosure := contact_weight_tendsto b a hθ (fun x hx => (hp x hx).le) hbnd haH
  have hDC : ContinuousOn (heightSlope b) (Iio 0) := fun t ht =>
    (height_deriv_positive b hb hB hpos ht).2.2.2.continuousWithinAt
  exact weighted_contact_elimination (heightWeight b) (heightSlope b) a
    (fun t => flux b a lam t * aPrime t) lam hlam
    (fun x hx => (hp x hx).le) hd hDC ha hMass hClosure hJI
    (fun t ht => by simp [flux, show t ∉ Iio (0:ℝ) from not_lt.mpr ht]) hJz (actual_height_trace_FTC b a aPrime lam hlam hb hB hpos ha haDiff haPrime)

theorem actual_contact_simplicity {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (left right : E →ₗ[ℝ] ℝ)
    -- Both charts are identified with the same real physical eigenspace.
    (hLeft : ∀ u, left u = 0 → u = 0) (hRight : ∀ u, right u = 0 → u = 0) :
    (∀ u ≠ 0, left u ≠ 0 ∧ right u ≠ 0) ∧ Module.finrank ℝ E ≤ 1 := by
  refine ⟨fun u hu => ⟨fun hz => hu (hLeft u hz), fun hz => hu (hRight u hz)⟩, ?_⟩
  have hi : Function.Injective left := by
    intro u v huv
    apply sub_eq_zero.1 (hLeft (u-v) _)
    rw [map_sub, huv, sub_self]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- Named chart and real-mode readouts after the classical conformal/weak Neumann
identifications. The fields do not state contact nonvanishing, strict slope,
L² flux at the singular contact, or injectivity of contact evaluation. -/
structure WeakContactChart (E : Type*) [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) where
  b : ℝ → ℝ
  theta : ℝ
  eval : E →ₗ[ℝ] ℝ
  trace : E → ℝ → ℝ
  tangential : E → ℝ → ℝ
  energy : E → ℝ
  htheta : 0 < theta
  htheta1 : theta < 1
  measHeight : Measurable b
  heightBound : ∃ B : ℝ, ∀ t ∈ Ioi (0:ℝ), 0 ≤ b t ∧ b t ≤ B
  heightSupport : 0 < heightMeasure (Function.support b)
  corner : ∃ C ≥ 0, ∀ t > 0, 0 ≤ b t ∧ b t ≤ C * t ^ theta
  traceCont : ∀ u, Continuous (trace u)
  traceAtContact : ∀ u, eval u = trace u 0
  mass : ∀ u, IntegrableOn (fun t => heightWeight b t * (trace u t)^2) (Iio 0)
  finiteLength : IntegrableOn (heightWeight b) (Iio (0:ℝ))
  sobolev : ∀ u r, 1 < r → r ≤ 2 → HalfLp (flux b (trace u) lam) r →
    PowerNear (fun t => trace u (-t)-trace u 0) (1-1/r)
  hilbert : (ℝ → ℝ) → ℝ → ℝ
  -- Named real Hilbert-transform skew quadratic convention on half-line-supported L² data.
  hilbertSkew : ∀ g : ℝ → ℝ, (∀ x ≥ 0, g x = 0) → HalfLp g 2 →
    Integrable (fun x => g x * hilbert g x) ∧ (∫ x, g x * hilbert g x) = 0
  -- Actual weak Neumann trace linkage, with no affine term.
  tangentialHilbert : ∀ u, tangential u =ᵐ[volume] (fun x => -hilbert (flux b (trace u) lam) x)
  traceDerivative : ∀ u x, x < 0 → HasDerivAt (trace u) (tangential u x) x
  traceDerivativeCont : ∀ u, ContinuousOn (tangential u) (Iio 0)
  selfTest : ∀ u, energy u = lam * ∫ t in Iio (0:ℝ), heightWeight b t * trace u t ^ 2
  zeroEnergyZeroTrace : ∀ u, energy u = 0 → (∀ t < 0, trace u t = 0) → u = 0

theorem WeakContactChart.eval_kernel_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (C : WeakContactChart E lam) :
    ∀ u, C.eval u = 0 → u = 0 := by
  intro u h0
  have ha0 : C.trace u 0 = 0 := (C.traceAtContact u).symm.trans h0
  have hSkew : HalfLp (flux C.b (C.trace u) lam) 2 →
      Integrable (fun x => flux C.b (C.trace u) lam x * C.tangential u x) ∧
      (∫ x, flux C.b (C.trace u) lam x * C.tangential u x) = 0 := by
    intro hp
    let g := flux C.b (C.trace u) lam
    obtain ⟨hi,hz⟩ := C.hilbertSkew g
      (fun x hx => by simp [g, flux, show x ∉ Iio (0:ℝ) from not_lt.mpr hx]) hp
    have he : (fun x => g x * C.tangential u x) =ᵐ[volume] (fun x => -(g x * C.hilbert g x)) :=
      (C.tangentialHilbert u).mono fun x hx => by
        change g x * C.tangential u x = _
        rw [hx, mul_neg]
    refine ⟨hi.neg.congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_neg, hz, neg_zero]
  have h := actual_contact_zero_forces_zero_trace C.b (C.trace u) (C.tangential u) lam C.theta
    hlam C.htheta C.htheta1 C.measHeight C.heightBound C.heightSupport C.corner
    (C.traceCont u) ha0 (C.mass u) C.finiteLength (C.sobolev u) hSkew (C.traceDerivative u) (C.traceDerivativeCont u)
  have hm : (∫ t in Iio (0:ℝ), heightWeight C.b t * C.trace u t ^ 2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [h x hx]
  exact C.zeroEnergyZeroTrace u (by rw [C.selfTest, hm, mul_zero]) h

theorem actual_planar_sloshing_contact_nonvanishing_and_simple
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {lam : ℝ} (hlam : 0 < lam) (left reflected : WeakContactChart E lam)
    (hEig : ∃ u : E, u ≠ 0) :
    (∀ u ≠ 0, left.eval u ≠ 0 ∧ reflected.eval u ≠ 0) ∧ Module.finrank ℝ E = 1 := by
  obtain ⟨hne,hle⟩ := actual_contact_simplicity left.eval reflected.eval
    (left.eval_kernel_zero hlam) (reflected.eval_kernel_zero hlam)
  refine ⟨hne, le_antisymm hle ?_⟩
  obtain ⟨u,hu⟩ := hEig
  letI : Nontrivial E := ⟨⟨u,0,hu⟩⟩
  exact Nat.succ_le_of_lt (Module.finrank_pos : 0 < Module.finrank ℝ E)

end SloshingContact
