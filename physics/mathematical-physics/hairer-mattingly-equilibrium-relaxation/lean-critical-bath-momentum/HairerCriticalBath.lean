import HairerBreather
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter MeasureTheory
open scoped Topology Interval
namespace HairerCriticalBath
open HairerBreather

noncomputable def exponent (n : ℕ) : ℝ := (2*(n:ℝ))/(2*(n:ℝ)-1)
noncomputable def coupling (k A : ℝ) := A^(-(2*(k-1)))
noncomputable def momentumExponent (k : ℝ) (d : ℕ) := k-2*(k-1)*(d:ℝ)
def distance (c i : ℕ) := if i<c then c-i else i-c

theorem critical_k_gt_one {n : ℕ} (hn : 0 < n) : 1<exponent n := by
  unfold exponent
  have h : (0:ℝ)<2*(n:ℝ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
  exact (lt_div_iff₀ h).2 (by linarith)

theorem critical_momentum_exponent {n : ℕ} (hn : 0 < n) (d : ℕ) :
    momentumExponent (exponent n) d = 2*((n:ℝ)-(d:ℝ))/(2*(n:ℝ)-1) := by
  have h : (0:ℝ)<2*(n:ℝ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
  unfold momentumExponent exponent
  field_simp
  ring

theorem coupling_tendsto {k : ℝ} (hk : 1<k) :
    Tendsto (coupling k) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact tendsto_rpow_neg_atTop (show 0<2*(k-1) by linarith)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
    exact Real.rpow_pos_of_pos hA _

theorem physical_power {k A : ℝ} (hA : 0 < A) (d : ℕ) :
    A^k*(coupling k A)^d=A^(momentumExponent k d) := by
  unfold coupling momentumExponent
  rw [←Real.rpow_natCast (A^(-(2*(k-1)))) d,←Real.rpow_mul hA.le,←Real.rpow_add hA]
  congr 1
  ring

theorem critical_scalar_limit {n d : ℕ} (hn : 0 < n) (hd : n     ≤     d) :
    Tendsto (fun A : ℝ => A^(momentumExponent (exponent n) d)) atTop
      (𝓝 (if d=n then (1:ℝ) else 0)) := by
  rw [critical_momentum_exponent hn d]
  by_cases he : d=n
  · simp [he]
  · rw [if_neg he]
    have hp : (0:ℝ)<2*(n:ℝ)-1 := by exact_mod_cast (show (0:ℤ)<2*(n:ℤ)-1 by omega)
    have hdn : (n:ℝ)<d := by exact_mod_cast (show n<d by omega)
    have hNeg : 2*((n:ℝ)-(d:ℝ))/(2*(n:ℝ)-1)<0 := div_neg_of_neg_of_pos (by linarith) hp
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hNeg))

noncomputable def bathQuarter {T : ℝ} (k : ℝ) (ν : ℝ→ℝ)
    (v : ℝ→ℕ→ClassicalProfile T) (j : ℕ) (A : ℝ) : Phase T :=
  (ν (coupling k A)*A^k) • classicalDVal (v (coupling k A) j)

noncomputable def limitQuarter {T : ℝ} (hT : 0     ≤     T) (ν0 : ℝ) (v0 : Phase T) (d : ℕ) : Phase T :=
  ν0 • primCLM hT ((ν0^2)⁻¹ • coefficient hT ν0 v0 (d-1))

theorem bath_quarter_limit_from_actual_tail {T : ℝ} (hT : 0<T) {n d : ℕ}
    (hn : 0 < n) (hd : n     ≤     d) (ν : ℝ→ℝ) (ν0 : ℝ) (v0 : Phase T)
    (v : ℝ→ℕ→ClassicalProfile T) (j : ℕ)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv : C2Tail hT.le ν0 v0 (fun e => v e j) d) :
    Tendsto (bathQuarter (exponent n) ν v j) atTop
      (𝓝 (if d=n then limitQuarter hT.le ν0 v0 d else 0)) := by
  let k := exponent n
  have he := coupling_tendsto (critical_k_gt_one hn)
  have hvd := hv.2.1.comp he
  have hνd := hν.comp he
  have hlim := (hνd.mul (critical_scalar_limit hn hd)).smul hvd
  apply (show Tendsto (fun A : ℝ => (ν (coupling k A)*A^momentumExponent k d) •
     ((coupling k A)^d)⁻¹ • classicalDVal (v (coupling k A) j)) atTop
       (𝓝 (if d=n then limitQuarter hT.le ν0 v0 d else 0)) from by
    by_cases hh : d=n <;> simpa [k,limitQuarter,hh] using hlim).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  have hε : 0<coupling k A := Real.rpow_pos_of_pos hA _
  rw [←physical_power hA d,smul_smul]
  have hm : (ν (coupling k A)*(A^k*(coupling k A)^d))*((coupling k A)^d)⁻¹=
      ν (coupling k A)*A^k := by
    rw [←mul_assoc, mul_assoc (ν (coupling k A) * A^k),mul_inv_cancel₀ (pow_ne_zero _ hε.ne'),mul_one]
  rw [hm]
  rfl


def quarterZero {T : ℝ} (hT : 0    ≤    T) : Icc 0 T := ⟨0,le_rfl,hT⟩
noncomputable def foldHalf {T : ℝ} (hT : 0    ≤    T) (f : Phase T) (t : ℝ) : ℝ :=
  extend hT f (T-|T-t|)-f (quarterZero hT)
noncomputable def reflectQuarter {T : ℝ} (hT : 0    ≤    T) (f : Phase T) (t : ℝ) : ℝ :=
  if t    ≤    2*T then foldHalf hT f t else -foldHalf hT f (t-2*T)

theorem foldHalf_continuous {T : ℝ} (hT : 0    ≤    T) (f : Phase T) :
    Continuous (foldHalf hT f) := by
  unfold foldHalf
  exact ((extend_cont hT f).comp (by fun_prop)).sub continuous_const

theorem foldHalf_zero {T : ℝ} (hT : 0    ≤    T) (f : Phase T) : foldHalf hT f 0=0 := by
  unfold foldHalf
  rw [sub_zero,abs_of_nonneg hT,sub_self]
  exact sub_eq_zero.mpr (extend_on_phase hT f (quarterZero hT))

theorem foldHalf_end {T : ℝ} (hT : 0    ≤    T) (f : Phase T) : foldHalf hT f (2*T)=0 := by
  unfold foldHalf
  rw [show T-2*T= -T by ring,abs_neg,abs_of_nonneg hT,sub_self]
  exact sub_eq_zero.mpr (extend_on_phase hT f (quarterZero hT))

theorem reflectQuarter_continuous {T : ℝ} (hT : 0    ≤    T) (f : Phase T) :
    Continuous (reflectQuarter hT f) := by
  unfold reflectQuarter
  apply Continuous.if_le (foldHalf_continuous hT f)
    (((foldHalf_continuous hT f).comp (by fun_prop)).neg) continuous_id continuous_const
  intro x hx
  change x=2*T at hx
  change foldHalf hT f x = -foldHalf hT f (x-2*T)
  rw [hx,sub_self,foldHalf_end,foldHalf_zero,neg_zero]

theorem reflectQuarter_eq_first {T : ℝ} (hT : 0    ≤    T) (f : Phase T) (t : Icc 0 T) :
    reflectQuarter hT f t.val = f t - f (quarterZero hT) := by
  have h₁ : 0    ≤    T-t.val := sub_nonneg.mpr t.prop.2
  have h₂ : t.val    ≤    2*T := by linarith [t.prop.2]
  rw [reflectQuarter,if_pos h₂,foldHalf,abs_of_nonneg h₁]
  rw [show T-(T-t.val)=t.val by ring,extend_on_phase hT f t]

theorem reflectQuarter_anti {T : ℝ} (hT : 0    ≤    T) (f : Phase T)
    (t : ℝ) (ht : t∈Icc 0 (2*T)) :
    reflectQuarter hT f (t+2*T) = -reflectQuarter hT f t := by
  rw [show reflectQuarter hT f t=foldHalf hT f t from if_pos ht.2]
  unfold reflectQuarter
  split
  · have h0 : t=0 := by linarith [ht.1]
    simp [h0,foldHalf_end,foldHalf_zero]
  · rw [show t+2*T-2*T=t by ring]

theorem reflectQuarter_end {T : ℝ} (hT : 0    ≤    T) (f : Phase T) :
    reflectQuarter hT f (4*T)=reflectQuarter hT f 0 := by
  have q (x : ℝ) (hx : x    ≤    2*T) : reflectQuarter hT f x=foldHalf hT f x :=
    if_pos hx
  rw [show 4*T=2*T+2*T by ring,reflectQuarter_anti hT f _ ⟨by positivity,le_rfl⟩,
    q _ le_rfl,q _ (by positivity),foldHalf_end,foldHalf_zero,neg_zero]

noncomputable def reflectMap {T : ℝ} (hT : 0    ≤    T) (f : Phase T) : Phase (4*T) :=
  ⟨fun t => reflectQuarter hT f t.val,(reflectQuarter_continuous hT f).comp continuous_subtype_val⟩

theorem foldHalf_add {T : ℝ} (hT : 0    ≤    T) (f g : Phase T) (t : ℝ) :
    foldHalf hT (f+g) t=foldHalf hT f t+foldHalf hT g t := by
  unfold foldHalf HairerBreather.extend
  simp only [ContinuousMap.add_apply]
  ring

theorem foldHalf_smul {T : ℝ} (hT : 0    ≤    T) (f : Phase T) (a t : ℝ) :
    foldHalf hT (a • f) t=a*foldHalf hT f t := by
  unfold foldHalf HairerBreather.extend
  simp only [ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem foldHalf_norm {T : ℝ} (hT : 0    ≤    T) (f : Phase T) (t : ℝ) :
    ‖foldHalf hT f t‖    ≤    2*‖f‖ := by
  unfold foldHalf HairerBreather.extend
  exact (norm_sub_le _ _).trans
    ((add_le_add (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)).trans_eq
      (by ring))

theorem reflectMap_norm {T : ℝ} (hT : 0    ≤    T) (f : Phase T) :
    ‖reflectMap hT f‖    ≤    2*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖reflectQuarter hT f t.val‖    ≤    _
  unfold reflectQuarter
  split
  · exact foldHalf_norm _ _ _
  · simpa using foldHalf_norm hT f (t.val-2*T)

noncomputable def reflectCLM {T : ℝ} (hT : 0    ≤    T) : Phase T →L[ℝ] Phase (4*T) :=
  ({ toFun := reflectMap hT
     map_add' := by
       intro f g
       ext t
       change reflectQuarter hT (f+g) t.val=reflectQuarter hT f t.val+reflectQuarter hT g t.val
       unfold reflectQuarter
       split <;> simp only [foldHalf_add,neg_add_rev,add_comm]
     map_smul' := by
       intro a f
       ext t
       change reflectQuarter hT (a • f) t.val=a*reflectQuarter hT f t.val
       unfold reflectQuarter
       split <;> simp only [foldHalf_smul,mul_neg]
   } : Phase T →ₗ[ℝ] Phase (4*T)).mkContinuous 2 (reflectMap_norm hT)


theorem reflect_map_is_actual {T : ℝ} (hT : 0<T) (v : ClassicalProfile T)
    (ho : ∀ t : ℝ, v.dq (-t) = -v.dq t)
    (ha : ∀ t : ℝ, v.dq (t+2*T) = -v.dq t) (t : Icc 0 (4*T)) :
    reflectCLM hT.le (classicalDVal v) t = v.dq t.val := by
  have h0 : v.dq 0=0 := by have h := ho 0; rw [neg_zero] at h; linarith
  have hHalf (s : ℝ) (hs : s∈Icc 0 (2*T)) :
      reflectQuarter hT.le (classicalDVal v) s=v.dq s := by
    rw [reflectQuarter,if_pos hs.2]
    by_cases hh : s   ≤   T
    · unfold foldHalf
      rw [abs_of_nonneg (sub_nonneg.mpr hh),show T-(T-s)=s by ring]
      rw [show HairerBreather.extend hT.le (classicalDVal v) s =
        classicalDVal v ⟨s,hs.1,hh⟩ from extend_on_phase _ _ ⟨s,hs.1,hh⟩]
      change v.dq s - v.dq 0 = _
      rw [h0,sub_zero]
    · unfold foldHalf
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hh)),show T-(-(T-s))=2*T-s by ring]
      have hr : 2*T-s∈Icc 0 T := ⟨by linarith [hs.2],by linarith [lt_of_not_ge hh]⟩
      rw [show HairerBreather.extend hT.le (classicalDVal v) (2*T-s) =
        classicalDVal v ⟨2*T-s,hr⟩ from extend_on_phase _ _ ⟨2*T-s,hr⟩]
      change v.dq (2*T-s)-v.dq 0 = v.dq s
      rw [h0,sub_zero,show 2*T-s= -s+2*T by ring,ha,ho,neg_neg]
  change reflectQuarter hT.le (classicalDVal v) t.val = _
  by_cases h : t.val    ≤    2*T
  · exact hHalf t.val ⟨t.prop.1,h⟩
  · have ht : t.val-2*T∈Icc 0 (2*T) := ⟨by linarith [lt_of_not_ge h],by linarith [t.prop.2]⟩
    have hanti := reflectQuarter_anti hT.le (classicalDVal v) _ ht
    rw [show t.val-2*T+2*T=t.val by ring,hHalf _ ht] at hanti
    rw [hanti,←ha,show t.val-2*T+2*T=t.val by ring]

noncomputable def average {T : ℝ} (hT : 0<T) (f : Phase (4*T)) : ℝ :=
  (4*T)⁻¹ * (primCLM (show 0   ≤   4*T by positivity) f) ⟨4*T,by constructor; positivity; exact le_rfl⟩

theorem average_continuous {T : ℝ} (hT : 0<T) : Continuous (average hT) := by
  unfold average
  apply continuous_const.mul
  exact (continuous_eval_const _).comp (primCLM _).continuous

theorem average_reflect_zero {T : ℝ} (hT : 0<T) (f : Phase T) :
    average hT (reflectCLM hT.le f)=0 := by
  let g := reflectQuarter hT.le f
  have hC := reflectQuarter_continuous hT.le f
  have h0 : (0:ℝ)   ≤   2*T := by positivity
  have h1 : 2*T   ≤   4*T := by linarith
  have hShift : (∫ t in 0..2*T, g (t+2*T)) = ∫ t in 2*T..4*T, g t := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,show 2*T+2*T=4*T by ring]
  have hAnti : (∫ t in 2*T..4*T, g t) = -(∫ t in 0..2*T, g t) := by
    rw [←hShift,←intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht =>
      reflectQuarter_anti hT.le f t (by simpa [uIcc_of_le h0] using ht)
  have hWhole := intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ:=volume) 0 (2*T)) (hC.intervalIntegrable (μ:=volume) (2*T) (4*T))
  have hz : (∫ t in 0..4*T, g t)=0 := by linarith
  unfold average
  have hInt :
      (∫ t in 0..4*T, HairerBreather.extend (show 0   ≤   4*T by positivity) (reflectCLM hT.le f) t)
      = ∫ t in 0..4*T, g t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show 0   ≤   4*T by positivity)] at ht
    exact extend_on_phase _ _ ⟨t,ht⟩
  change (4*T)⁻¹ * (∫ t in 0..4*T, HairerBreather.extend _ (reflectCLM hT.le f) t)=_
  rw [hInt,hz,mul_zero]

theorem limitQuarter_zero_turn {T : ℝ} (hT : 0<T) (ν0 : ℝ) (v0 : Phase T) (d : ℕ) :
    limitQuarter hT.le ν0 v0 d (quarterZero hT.le)=0 := by
  change ν0 * (∫ t in 0..0, HairerBreather.extend hT.le
    ((ν0^2)⁻¹ • coefficient hT.le ν0 v0 (d-1)) t)=0
  rw [intervalIntegral.integral_same,mul_zero]

theorem limitQuarter_nonzero_inside {T : ℝ} (hT : 0<T) (ν0 : ℝ) (hν0 : 0<ν0)
    (v0 : Phase T) (hV : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (d : ℕ) (x : Icc 0 T) (hx : 0 < x.val) : limitQuarter hT.le ν0 v0 d x≠0 := by
  let f := coefficient hT.le ν0 v0 (d-1)
  let s := (-1:ℝ)^(d-1)
  have hs (u : Icc 0 T) (hu : u.val∈Ioo 0 T) : 0<(s • f) u :=
    coefficient_alternating hT ν0 hν0 v0 hV _ u hu
  have hpos := positive_prim hT.le (s • f) hs x.val ⟨hx,x.prop.2⟩
  have hf : prim hT.le f x.val≠0 := by
    rw [prim_scale] at hpos
    intro h
    rw [h,mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  change ν0*prim hT.le ((ν0^2)⁻¹ • f) x.val≠0
  rw [prim_scale]
  exact mul_ne_zero hν0.ne' (mul_ne_zero (by positivity) hf)

theorem limit_cycle_positive_variance {T : ℝ} (hT : 0<T) (ν0 : ℝ) (hν0 : 0<ν0)
    (v0 : Phase T) (hV : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x) (d : ℕ) :
    0<average hT ((reflectCLM hT.le (limitQuarter hT.le ν0 v0 d))^2) := by
  let f := limitQuarter hT.le ν0 v0 d
  let g : Phase (4*T) := (reflectCLM hT.le f)^2
  let G := HairerBreather.extend (T:=4*T) (by positivity) g
  have nneg : ∀ᶠ t : ℝ in ae volume, 0   ≤   G t := Eventually.of_forall fun t => by
    change 0   ≤   (reflectCLM hT.le f (Set.projIcc 0 (4*T) (by positivity) t))^2
    positivity
  have hsub : Ioc (0:ℝ) T ⊆ Function.support G ∩ Ioc 0 (4*T) := by
    intro t ht
    have htp : t∈Icc 0 (4*T) := ⟨ht.1.le,by linarith [ht.2,hT]⟩
    refine ⟨?_,ht.1,htp.2⟩
    change G t≠0
    rw [show G t=g ⟨t,htp⟩ from extend_on_phase (show 0  ≤  4*T by positivity) g ⟨t,htp⟩]
    change (reflectQuarter hT.le f t)^2≠0
    rw [reflectQuarter_eq_first hT.le f ⟨t,ht.1.le,ht.2⟩]
    rw [limitQuarter_zero_turn hT ν0 v0 d,sub_zero]
    exact pow_ne_zero _ (limitQuarter_nonzero_inside hT ν0 hν0 v0 hV d _ ht.1)
  have hVol : 0 < volume (Function.support G ∩ Ioc 0 (4*T)) :=
    (show 0<volume (Ioc (0:ℝ) T) by rw [Real.volume_Ioc,sub_zero]; exact ENNReal.ofReal_pos.mpr hT)
      |>.trans_le (measure_mono hsub)
  have hGInt : IntervalIntegrable G volume 0 (4*T) := (extend_cont _ g).intervalIntegrable _ _
  have hh := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae nneg hGInt).2
    ⟨by positivity,hVol⟩
  change 0<(4*T)⁻¹*(∫ t in 0..4*T,G t)
  exact mul_pos (by positivity) hh


def bathIndex (N : ℕ) (b : Bool) : ℕ := if b then N else 0
def bathDistance (N : ℕ) (b : Bool) : ℕ := distance (N/2) (bathIndex N b)
theorem bathDistance_actual {N : ℕ} (hN : 2  ≤  N) (b : Bool) :
    bathDistance N b = if b then N-N/2 else N/2 := by
  cases b <;> unfold bathDistance bathIndex distance <;> simp <;> omega

theorem angular_frequency_times_amplitude {A k u : ℝ} (hA : 0 < A) :
    (u*A^(k-1))*A=u*A^k := by
  rw [mul_assoc]
  have hh : A^(k-1)*A = A^k := by
    conv_lhs => rhs; rw [←Real.rpow_one A]
    rw [←Real.rpow_add hA,sub_add_cancel]
  rw [hh]

noncomputable def actualBathMomentum {T : ℝ} (hT : 0<T) (N : ℕ) (ν : ℝ→ℝ)
    (v : ℝ→ℕ→ClassicalProfile T) (b : Bool) (A : ℝ) : Phase (4*T) :=
  reflectCLM hT.le (bathQuarter (exponent (N/2)) ν v (bathIndex N b) A)

noncomputable def limitingBathMomentum {T : ℝ} (hT : 0<T) (N : ℕ) (ν0 : ℝ)
    (v0 : Phase T) (b : Bool) : Phase (4*T) :=
  if bathDistance N b=N/2 then reflectCLM hT.le (limitQuarter hT.le ν0 v0 (N/2)) else 0

/-- Part IV (S1), before the essential-spectrum analysis: both actual boundary
momentum limits, their zero means and their squared phase averages. -/
theorem actual_critical_bath_breather_limit_S1 {T : ℝ} (hT : 0<T) (N : ℕ) (hN : 2  ≤  N)
    (ν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0) (v : ℝ→ℕ→ClassicalProfile T) (v0 : Phase T)
    (hV : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hc : Tendsto (fun ε => classicalVal (v ε (N/2))) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hAway : ∀ j : ℕ, j  ≤  N → j≠N/2 →
       Tendsto (fun ε => classicalVal (v ε j)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ᶠ ε in 𝓝[>] (0:ℝ), PhysicalPath N (N/2) (exponent (N/2)) ε (ν ε) (v ε))
    (ho : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (b : Bool) (t : ℝ),
        (v ε (bathIndex N b)).dq (-t) = -(v ε (bathIndex N b)).dq t)
    (ha : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (b : Bool) (t : ℝ),
        (v ε (bathIndex N b)).dq (t+2*T) = -(v ε (bathIndex N b)).dq t) :
    ∀ b : Bool,
      (∀ᶠ A in atTop, ∀ t : Icc 0 (4*T),
        actualBathMomentum hT N ν v b A t =
          ((ν (coupling (exponent (N/2)) A) * A^(exponent (N/2)-1))*A) *
             (v (coupling (exponent (N/2)) A) (bathIndex N b)).dq t.val) ∧
      Tendsto (actualBathMomentum hT N ν v b) atTop (𝓝 (limitingBathMomentum hT N ν0 v0 b)) ∧
      (∀ A, average hT (actualBathMomentum hT N ν v b A)=0) ∧
      average hT (limitingBathMomentum hT N ν0 v0 b)=0 ∧
      Tendsto (fun A => average hT ((actualBathMomentum hT N ν v b A)^2)) atTop
        (𝓝 (average hT ((limitingBathMomentum hT N ν0 v0 b)^2))) ∧
      (0<average hT ((limitingBathMomentum hT N ν0 v0 b)^2) ↔ bathDistance N b=N/2) := by
  let n := N/2
  let k := exponent n
  have hn : 0<n := by dsimp [n]; omega
  have hk : 1<k := critical_k_gt_one hn
  have hε := coupling_tendsto hk
  intro b
  let j := bathIndex N b
  let d := bathDistance N b
  have hj : j  ≤  N ∧ j≠n := by
    cases b <;> dsimp [j,bathIndex,n] <;> omega
  have hnd : n  ≤  d := by
    rw [show d=bathDistance N b from rfl,bathDistance_actual hN]
    split <;> dsimp [n] <;> omega
  have hv := actual_all_finite_chain_breather_tails hT (N:=N) (c:=n)
    (by dsimp [n]; omega) k hk ν ν0 hν0 v v0 hV hν hc hAway hODE j hj.1 hj.2
  have ht : C2Tail hT.le ν0 v0 (fun e => v e j) d := hv
  have hlim := (reflectCLM hT.le).continuous.continuousAt.tendsto.comp
     (bath_quarter_limit_from_actual_tail hT hn hnd ν ν0 v0 v j hν ht)
  have hL : Tendsto (actualBathMomentum hT N ν v b) atTop
      (𝓝 (limitingBathMomentum hT N ν0 v0 b)) := by
    by_cases hNear : d=n
    · simpa [actualBathMomentum,limitingBathMomentum,hNear,d,n,k,j] using hlim
    · have hNear' : bathDistance N b≠N/2 := hNear
      have h := hlim
      rw [if_neg hNear] at h
      simpa [actualBathMomentum,limitingBathMomentum,hNear',n,k,j] using h
  refine ⟨?_,hL,fun A => average_reflect_zero hT _,?_,?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ),hε.eventually ho,hε.eventually ha] with A hA hO hA' t
    rw [angular_frequency_times_amplitude hA]
    change reflectCLM hT.le ((ν (coupling k A)*A^k) • classicalDVal (v (coupling k A) j)) t =
      (ν (coupling k A)*A^k)*(v (coupling k A) j).dq t.val
    rw [map_smul]
    change (ν (coupling k A)*A^k)*reflectCLM hT.le (classicalDVal (v (coupling k A) j)) t = _
    rw [reflect_map_is_actual hT _ (hO b) (hA' b)]
  · unfold limitingBathMomentum
    split
    · exact average_reflect_zero hT _
    · simp [average]
  · exact (average_continuous hT).continuousAt.tendsto.comp (hL.pow 2)
  · unfold limitingBathMomentum
    split
    · rename_i hNear
      simp [limit_cycle_positive_variance hT ν0 hν0 v0 hV,hNear]
    · rename_i hFar
      simp [average,hFar]


theorem critical_bath_nearness_parity {N : ℕ} (hN : 2 ≤ N) :
    bathDistance N false=N/2 ∧ (bathDistance N true=N/2 ↔ N%2=0) := by
  rw [bathDistance_actual hN false,bathDistance_actual hN true]
  simp only [Bool.false_eq_true,if_false,if_true,true_and]
  omega

theorem phase_average_at_quarter_pi (f : Phase (4*(Real.pi/2))) :
    average (T:=Real.pi/2) (by positivity) f =
      (2*Real.pi)⁻¹*(∫ t in 0..(2*Real.pi),
        HairerBreather.extend (T:=4*(Real.pi/2)) (by positivity) f t) := by
  change (4*(Real.pi/2))⁻¹*(∫ t in 0..(4*(Real.pi/2)),
    HairerBreather.extend (T:=4*(Real.pi/2)) (by positivity) f t) = _
  have h : 4*(Real.pi/2)=2*Real.pi := by ring
  congr 1
  · rw [h]
  · exact congrArg (fun b : ℝ => ∫ t in 0..b, HairerBreather.extend (T:=4*(Real.pi/2)) (by positivity) f t) h


/-- The derivative symmetries in the physical readout follow from the
even, half-antisymmetric (C^1) angular branch itself. -/
theorem derivative_symmetries_of_angular_branch {T : ℝ} (v : ClassicalProfile T)
    (hder : ∀ t : ℝ, HasDerivAt v.q (v.dq t) t)
    (hEven : ∀ t : ℝ, v.q (-t)=v.q t)
    (hAnti : ∀ t : ℝ, v.q (t+2*T)= -v.q t) :
    (∀ t : ℝ, v.dq (-t)= -v.dq t) ∧ (∀ t : ℝ, v.dq (t+2*T)= -v.dq t) := by
  constructor
  · intro t
    have h := (hder (-t)).comp t (hasDerivAt_neg t)
    have hh : HasDerivAt (fun s => v.q (-s)) (-v.dq (-t)) t := by
      simpa [mul_neg,mul_one] using h
    have heq := (hh.congr_of_eventuallyEq (Eventually.of_forall fun s => (hEven s).symm)).unique (hder t)
    linarith
  · intro t
    have h := (hder (t+2*T)).comp t ((hasDerivAt_id t).add_const (2*T))
    have hh : HasDerivAt (fun s => v.q (s+2*T)) (v.dq (t+2*T)) t := by
      simpa using h
    exact (hh.congr_of_eventuallyEq (Eventually.of_forall fun s => (hAnti s).symm)).unique (hder t).neg

end HairerCriticalBath
