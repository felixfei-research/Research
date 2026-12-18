import ZwartKilledRoughness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ZwartRough

noncomputable def localLamperti (f : ℝ→ℝ) (x y : ℝ) : ℝ :=
  ∫ u in x..y,(f u)⁻¹

theorem local_lamperti_bounds {f : ℝ→ℝ} {x h m M : ℝ}
    (hh : 0<h) (hm : 0<m) (hM : 0<M)
    (hf : ContinuousOn f (Icc x (x+h)))
    (hB : ∀ u∈Icc x (x+h),m≤f u ∧ f u≤M) :
    h/M≤localLamperti f x (x+h) ∧ localLamperti f x (x+h)≤h/m := by
  have hxh : x≤x+h := by linarith
  have hci : ContinuousOn (fun u=>(f u)⁻¹) (Icc x (x+h)) :=
    hf.inv₀ (fun u hu => (hm.trans_le (hB u hu).1).ne')
  have hii : IntervalIntegrable (fun u=>(f u)⁻¹) volume x (x+h) := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hxh]
  have lower := intervalIntegral.integral_mono_on hxh (intervalIntegrable_const (c:=M⁻¹)) hii
    (fun u hu => inv_anti₀ (hm.trans_le (hB u hu).1) (hB u hu).2)
  have upper := intervalIntegral.integral_mono_on hxh hii (intervalIntegrable_const (c:=m⁻¹))
    (fun u hu => inv_anti₀ hm (hB u hu).1)
  rw [intervalIntegral.integral_const] at lower upper
  simpa only [add_sub_cancel_left,smul_eq_mul,div_eq_mul_inv,localLamperti] using And.intro lower upper

theorem lamperti_local_roughness {f q : ℝ→ℝ} {x β : ℝ}
    (hβ : 0≤β) (hf : ContinuousAt f x) (hf0 : 0<f x)
    (hfc : ∃ R>0, ContinuousOn f (Icc x (x+R)))
    (hChange : ∃ R>0,∀ y∈Icc x (x+R),q (localLamperti f x y)=f y)
    (hRough : ¬rightPointHolder f x β) : ¬rightPointHolder q 0 β := by
  rintro ⟨C,hC,η,hη,hHold⟩
  obtain ⟨R₁,hR₁,hc⟩ := hfc
  obtain ⟨R₂,hR₂,he⟩ := hChange
  have hzero : localLamperti f x x=0 := by simp [localLamperti]
  have h_base : q 0=f x := by
    simpa only [hzero] using he x ⟨le_rfl, (by linarith)⟩
  let m := f x/2
  let M := 2*f x
  have hm : 0<m := by dsimp [m]; linarith
  have hM : 0<M := by dsimp [M]; linarith
  obtain ⟨R,hR,hRB⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually_const_lt (show m<f x by dsimp [m]; linarith)).and
      (hf.eventually_lt_const (show f x<M by dsimp [M]; linarith)))
  apply hRough
  refine ⟨C*(m⁻¹)^β,by positivity,min (min R (m*η)) (min R₁ R₂),by positivity,?_⟩
  intro h hh
  have hmin := lt_min_iff.mp hh.2
  have h₁ := lt_min_iff.mp hmin.1
  have h₂ := lt_min_iff.mp hmin.2
  have hcap : Icc x (x+h) ⊆ Icc x (x+R₁) := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have hB (u) (hu : u∈Icc x (x+h)) : m≤f u ∧ f u≤M := by
    have H : dist u x<R := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    exact ⟨(hRB H).1.le,(hRB H).2.le⟩
  obtain ⟨hl,hu⟩ := local_lamperti_bounds hh.1 hm hM (hc.mono hcap) hB
  have hClock : localLamperti f x (x+h)∈Ioo 0 η :=
    ⟨(div_pos hh.1 hM).trans_le hl,hu.trans_lt ((div_lt_iff₀ hm).2 (by linarith [h₁.2]))⟩
  have hhq := hHold _ hClock
  rw [zero_add,he _ ⟨(by linarith [hh.1]),(by linarith [h₂.2])⟩,h_base] at hhq
  refine hhq.trans ?_
  have hscale := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hClock.1.le hu hβ) hC
  exact hscale.trans_eq (by rw [div_eq_mul_inv,Real.mul_rpow hh.1.le (by positivity)]; ring)

theorem ps_lamperti_roughness {P Q : Type*}
    [MeasurableSpace P] [MeasurableSpace Q]
    (μ : Measure P) (ν : Measure Q) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (pre : P→ℝ→ℝ) (post : Q→ℝ→ℝ)
    (hp : ∀ y,Measurable (fun ω=>pre ω y)) (hq : ∀ y,Measurable (fun ω=>post ω y))
    (W : ℝ→ℝ) {x α β k L : ℝ} (hA : 0<W x) (hα0 : 1<α) (hα1 : α<2)
    (hβ : (α-1)/2<β) (hk : 0<k) (hL : 0≤L)
    (hAsym : Tendsto (fun h=>W h/h^(α-1)) (𝓝[>] 0) (𝓝 k))
    (hLip : ∀ᶠ h : ℝ in 𝓝[>] 0, |W (x+h)-W x|≤L*h)
    (hKac : ∀ n, KilledIncrementMoments
      (ν.map (fun ω=>spatialIncrement (post ω) x (dyadic n)))
      (W x) (W (x+dyadic n)-W x) (W (dyadic n)))
    (q : P×Q → ℝ → ℝ)
    (Good : Set (P×Q)) (hGoodm : MeasurableSet Good) (hGood : ∀ᵐ z ∂μ.prod ν, z∈Good)
    (hInput : ∀ z ∈ Good, let f := (fun y : ℝ => pre z.1 y+post z.2 y);
      ContinuousAt f x ∧ 0<f x ∧ (∃ R>0, ContinuousOn f (Icc x (x+R))) ∧
      (∃ R>0, ∀ y∈Icc x (x+R), q z (localLamperti f x y)=f y)) :
    ∃ S : Set (P×Q), MeasurableSet S ∧ ENNReal.ofReal (1/6144:ℝ)≤(μ.prod ν) S ∧
      ∀ z∈S, ¬rightPointHolder (q z) 0 β := by
  obtain ⟨S,hm,hS,hRough⟩ := killed_stable_localtime_no_right_holder μ ν pre post hp hq
    W hA hα0 hα1 hβ hk hL hAsym hLip hKac
  refine ⟨S∩Good,hm.inter hGoodm,?_,?_⟩
  · rwa [measure_inter_conull (ae_iff.mp hGood)]
  · intro z hz
    obtain ⟨hc,hf0,hloc,hChange⟩ := hInput z hz.2
    exact lamperti_local_roughness (by linarith) hc hf0 hloc hChange (hRough z hz.1)

end ZwartRough
