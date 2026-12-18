import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace HairerBreather

theorem weighted_max_path {L : ℕ} {c ε : ℝ} (hc : 0<c) (he : 0<ε) (hsmall : 2*c*ε<1)
    (x : ℕ→ℝ) (hpos : ∀ i, 0≤x i) (hstop : x (L+1)=0)
    (hrec : ∀ i : ℕ, 1 ≤ i → i ≤ L → x i ≤ c*ε*(x (i-1)+x (i+1))) :
    ∀ i : ℕ, i ≤ L → x i ≤ x 0*(2*c*ε)^i := by
  let r := 2*c*ε
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := hsmall
  let w (i : ℕ) := x i / r^i
  let s := (Finset.range (L+1)).image w
  have hS : s.Nonempty := ⟨w 0, Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  let m := s.max' hS
  have hM : ∃ j≤L, m=w j := by
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.1 (Finset.max'_mem s hS)
    exact ⟨j,by have h := Finset.mem_range.1 hj; omega,heq.symm⟩
  have hupper (i : ℕ) (hi : i≤L) : w i≤m :=
    Finset.le_max' s _ (Finset.mem_image.2 ⟨i,Finset.mem_range.2 (by omega),rfl⟩)
  have hm0 : 0≤m := (div_nonneg (hpos 0) (by positivity)).trans (hupper 0 (by omega))
  obtain ⟨j,hj,hmj⟩ := hM
  by_cases hmZero : m=0
  · intro i hi
    have hw := hupper i hi
    rw [hmZero] at hw
    have hh := (div_le_iff₀ (pow_pos hr i)).1 hw
    have h0 : 0≤x 0*r^i := mul_nonneg (hpos 0) (by positivity)
    linarith
  · have hm : 0<m := lt_of_le_of_ne hm0 fun h => hmZero h.symm
    have hJ : j=0 := by
      by_contra hJ'
      have hjp : 1≤j := by omega
      have ha := (div_le_iff₀ (pow_pos hr (j-1))).1 (hupper (j-1) (by omega))
      have hb : x (j+1)≤m*r^(j+1) := by
        by_cases hj' : j=L
        · rw [hj',hstop]; positivity
        · exact (div_le_iff₀ (pow_pos hr _)).1 (hupper _ (by omega))
      have hEq : x j=m*r^j := by
        symm
        exact (eq_div_iff (pow_pos hr j).ne').1 hmj
      have h1 := hrec j hjp hj
      have h2 := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0≤c*ε)
      have hs := h1.trans h2
      rw [hEq,show j=j-1+1 by omega] at hs
      rw [show j-1+1-1=j-1 by omega,pow_succ,pow_succ,pow_succ] at hs
      have h3 : (m*r^(j-1))*r ≤ (m*r^(j-1))*(c*ε*(1+r^2)) := by nlinarith only [hs]
      have h4 := le_of_mul_le_mul_left h3 (mul_pos hm (pow_pos hr _))
      have hh : r^2<1 := by nlinarith only [hr,hr1,mul_pos (sub_pos.mpr hr1) (by positivity : 0<1+r)]
      have hp := mul_pos (mul_pos hc he) (sub_pos.mpr hh)
      have hre : r=2*(c*ε) := by dsimp [r]; ring
      rw [hre] at h4
      nlinarith only [h4,hp]
    intro i hi
    have hw := (div_le_iff₀ (pow_pos hr i)).1 (hupper i hi)
    simpa [hmj,hJ,w] using hw

abbrev Phase (T : ℝ) := C(Set.Icc 0 T, ℝ)

noncomputable def extend {T : ℝ} (hT : 0≤T) (f : Phase T) (x : ℝ) : ℝ :=
  f (Set.projIcc 0 T hT x)

theorem extend_cont {T : ℝ} (hT : 0≤T) (f : Phase T) : Continuous (extend hT f) :=
  f.continuous.comp continuous_projIcc

noncomputable def prim {T : ℝ} (hT : 0≤T) (f : Phase T) (x : ℝ) : ℝ :=
  ∫ t in 0..x, extend hT f t

theorem prim_deriv {T : ℝ} (hT : 0≤T) (f : Phase T) (x : ℝ) :
    HasDerivAt (prim hT f) (extend hT f x) x := by
  unfold prim
  exact intervalIntegral.integral_hasDerivAt_right ((extend_cont hT f).intervalIntegrable _ _)
    (extend_cont hT f).aestronglyMeasurable.stronglyMeasurableAtFilter (extend_cont hT f).continuousAt

noncomputable def invFun {T : ℝ} (hT : 0≤T) (f : Phase T) (x : ℝ) : ℝ :=
  -(∫ y in x..T, prim hT f y)

theorem invFun_deriv {T : ℝ} (hT : 0≤T) (f : Phase T) (x : ℝ) :
    HasDerivAt (invFun hT f) (prim hT f x) x := by
  have hc : Continuous (prim hT f) := continuous_iff_continuousAt.2
    (fun z => (prim_deriv hT f z).continuousAt)
  unfold invFun
  convert (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg using 1
  simp

noncomputable def Inv {T : ℝ} (hT : 0≤T) (f : Phase T) : Phase T :=
  ⟨fun x => invFun hT f x, (continuous_iff_continuousAt.2 fun z =>
    (invFun_deriv hT f z).continuousAt).comp continuous_subtype_val⟩

theorem inv_ND_data {T : ℝ} (hT : 0≤T) (f : Phase T) :
    invFun hT f T=0 ∧ deriv (invFun hT f) 0=0 ∧
    ∀ x, HasDerivAt (deriv (invFun hT f)) (extend hT f x) x := by
  refine ⟨by simp [invFun],by rw [(invFun_deriv hT f 0).deriv]; simp [prim],?_⟩
  have he : deriv (invFun hT f) = prim hT f := funext fun x => (invFun_deriv hT f x).deriv
  rw [he]
  exact prim_deriv hT f

theorem invNorm {T : ℝ} (hT : 0≤T) (f : Phase T) :
    ‖Inv hT f‖≤T^2*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖invFun hT f x.val‖ ≤ _
  have hB (y : ℝ) (hy : y∈uIoc x.val T) : ‖prim hT f y‖≤T*‖f‖ := by
    rw [uIoc_of_le x.prop.2] at hy
    have h0 : 0≤y := x.prop.1.trans hy.1.le
    have hP := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=y)
      (fun t _ => ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 T hT t))
    unfold prim extend
    rw [sub_zero,abs_of_nonneg h0] at hP
    linarith only [hP,mul_le_mul_of_nonneg_left hy.2 (norm_nonneg f)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hB
  unfold invFun
  rw [abs_of_nonneg (sub_nonneg.mpr x.prop.2)] at h
  rw [norm_neg]
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_right (sub_le_self T x.prop.1) (show 0≤T*‖f‖ by positivity)
  nlinarith only [hh]


theorem prim_add {T : ℝ} (hT : 0≤T) (f g : Phase T) (x : ℝ) :
    prim hT (f+g) x = prim hT f x + prim hT g x := by
  unfold prim
  change (∫ t in 0..x, extend hT f t + extend hT g t) = _
  exact intervalIntegral.integral_add ((extend_cont hT f).intervalIntegrable _ _)
    ((extend_cont hT g).intervalIntegrable _ _)

theorem prim_scale {T : ℝ} (hT : 0≤T) (c : ℝ) (f : Phase T) (x : ℝ) :
    prim hT (c • f) x = c * prim hT f x := by
  unfold prim
  change (∫ t in 0..x, c * extend hT f t) = _
  simp

theorem prim_cont {T : ℝ} (hT : 0≤T) (f : Phase T) : Continuous (prim hT f) :=
  continuous_iff_continuousAt.2 (fun z => (prim_deriv hT f z).continuousAt)

theorem Inv_add {T : ℝ} (hT : 0≤T) (f g : Phase T) :
    Inv hT (f+g) = Inv hT f + Inv hT g := by
  ext x
  change invFun hT (f+g) x.val = invFun hT f x.val+invFun hT g x.val
  unfold invFun
  simp_rw [prim_add]
  rw [intervalIntegral.integral_add ((prim_cont hT f).intervalIntegrable _ _)
    ((prim_cont hT g).intervalIntegrable _ _)]
  ring

theorem Inv_scale {T : ℝ} (hT : 0≤T) (c : ℝ) (f : Phase T) :
    Inv hT (c • f)=c • Inv hT f := by
  ext x
  change invFun hT (c • f) x.val=c*invFun hT f x.val
  unfold invFun
  simp_rw [prim_scale]
  rw [intervalIntegral.integral_const_mul]
  ring

noncomputable def invCLM {T : ℝ} (hT : 0≤T) : Phase T →L[ℝ] Phase T :=
  ({ toFun := Inv hT
     map_add' := Inv_add hT
     map_smul' := Inv_scale hT } : Phase T →ₗ[ℝ] Phase T).mkContinuous (T^2) (invNorm hT)

theorem ND_unique {T : ℝ} (hT : 0≤T) (f : Phase T)
    (q q' : ℝ→ℝ) (hD : q T=0) (hN : q' 0=0)
    (hq : ∀ x ∈ Icc 0 T, HasDerivAt q (q' x) x)
    (hq' : ∀ x ∈ Icc 0 T, HasDerivAt q' (extend hT f x) x) :
    ∀ x ∈ Icc 0 T, q x=invFun hT f x := by
  have hprim (x : ℝ) (hx : x∈Icc 0 T) : q' x=prim hT f x := by
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
      (fun y hy => hq' y (by rw [uIcc_of_le hx.1] at hy; exact ⟨hy.1,hy.2.trans hx.2⟩))
      ((extend_cont hT f).intervalIntegrable _ _)
    simpa [hN,prim] using hf.symm
  intro x hx
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=T)
    (show ∀ y∈uIcc x T, HasDerivAt q (prim hT f y) y from fun y hy => by
      rw [uIcc_of_le hx.2] at hy
      have hy' : y∈Icc 0 T := ⟨hx.1.trans hy.1,hy.2⟩
      rw [←hprim y hy']
      exact hq y hy')
    ((prim_cont hT f).intervalIntegrable _ _)
  simpa [invFun,hD] using congrArg Neg.neg hf.symm

noncomputable def pin {T : ℝ} (p : ℝ) (hp : 0≤p) (f : Phase T) : Phase T :=
  ⟨fun x => |f x|^p*f x, (f.continuous.abs.rpow_const (fun _ => Or.inr hp)).mul f.continuous⟩

theorem pin_norm {T : ℝ} (p : ℝ) (hp : 0≤p) (f : Phase T) :
    ‖pin p hp f‖≤‖f‖^p*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖|f x|^p*f x‖≤_
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x) hp)
    (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

def degree (L i : ℕ) : ℝ := if i=L then 1 else 2

theorem degree_range (L i : ℕ) : 0≤degree L i ∧ degree L i≤2 := by
  unfold degree
  split <;> norm_num

def integralChain {T : ℝ} (hT : 0≤T) (L : ℕ) (p : ℝ) (hp : 0≤p)
    (ε ν : ℝ) (v : ℕ→Phase T) : Prop :=
  v (L+1)=0 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ L →
    v i = (ν^2)⁻¹ • invCLM hT
      (ε • (v (i-1)+v (i+1)-degree L i • v i)-pin p hp (v i))

theorem nonlinear_norm_recursion {T : ℝ} (hT : 0≤T) {L : ℕ} {p : ℝ} (hp : 0≤p)
    {ε ν C : ℝ} (he : 0<ε) (hν : 0<ν) (hC : 0<C)
    (hCbound : T^2/(ν^2)≤C) (v : ℕ→Phase T)
    (hChain : integralChain hT L p hp ε ν v)
    (hSmall : ∀ i : ℕ, 1 ≤ i → i ≤ L → C*(2*ε+‖v i‖^p)≤1/2) :
    ∀ i : ℕ, 1 ≤ i → i ≤ L → ‖v i‖≤(2*C)*ε*(‖v (i-1)‖+‖v (i+1)‖) := by
  intro i hi hL
  have hr (j : ℕ) : 0≤‖v j‖ := norm_nonneg _
  have hv := congrArg (norm) (hChain.2 i hi hL)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(ν^2)⁻¹)] at hv
  have hb := mul_le_mul_of_nonneg_left
    (invNorm hT (ε • (v (i-1)+v (i+1)-degree L i • v i)-pin p hp (v i))) (by positivity : 0≤(ν^2)⁻¹)
  have hb' : ‖v i‖ ≤ C*‖ε • (v (i-1)+v (i+1)-degree L i • v i)-pin p hp (v i)‖ := by
    refine (hv.trans_le hb).trans ?_
    rw [←mul_assoc,mul_comm ((ν^2)⁻¹),←div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hCbound (norm_nonneg _)
  have hpV := pin_norm p hp (v i)
  have hdeg := degree_range L i
  have hsub := norm_sub_le (v (i-1)+v (i+1)) (degree L i • v i)
  rw [norm_smul,Real.norm_of_nonneg hdeg.1] at hsub
  have hδ := norm_add_le (v (i-1)) (v (i+1))
  have hA : ‖v (i-1)+v (i+1)-degree L i • v i‖≤‖v (i-1)‖+‖v (i+1)‖+2*‖v i‖ :=
    hsub.trans (add_le_add hδ (mul_le_mul_of_nonneg_right hdeg.2 (hr _)))
  have hE := norm_sub_le (ε • (v (i-1)+v (i+1)-degree L i • v i)) (pin p hp (v i))
  rw [norm_smul,Real.norm_of_nonneg he.le] at hE
  have hTot := hE.trans (add_le_add (mul_le_mul_of_nonneg_left hA he.le) hpV)
  have h1 := hb'.trans (mul_le_mul_of_nonneg_left hTot hC.le)
  have h2 := mul_le_mul_of_nonneg_right (hSmall i hi hL) (hr i)
  nlinarith only [h1,h2]

theorem actual_nonlinear_tail_bound {T : ℝ} (hT : 0≤T) {L : ℕ} {p : ℝ} (hp : 0≤p)
    {ε ν C : ℝ} (he : 0<ε) (hν : 0<ν) (hC : 0<C)
    (hSmallE : 4*C*ε<1) (hCbound : T^2/(ν^2)≤C) (v : ℕ→Phase T)
    (hChain : integralChain hT L p hp ε ν v)
    (hSmall : ∀ i : ℕ, 1 ≤ i → i ≤ L → C*(2*ε+‖v i‖^p)≤1/2) :
    ∀ i : ℕ, i ≤ L → ‖v i‖≤‖v 0‖*(4*C)^i*ε^i := by
  have hh := weighted_max_path (c:=2*C) (ε:=ε) (by positivity) he (by linarith)
    (fun i => ‖v i‖) (fun i => norm_nonneg _) (by change ‖v (L+1)‖=0; rw [hChain.1,norm_zero])
    (nonlinear_norm_recursion hT hp he hν hC hCbound v hChain hSmall)
  intro i hi
  have h := hh i hi
  rw [show 2*(2*C)*ε=(4*C)*ε by ring,mul_pow] at h
  simpa [mul_assoc] using h


theorem extend_on_phase {T : ℝ} (hT : 0≤T) (f : Phase T) (x : Icc 0 T) :
    extend hT f x.val=f x := by
  unfold extend
  simp

theorem positive_prim {T : ℝ} (hT : 0≤T) (f : Phase T)
    (hf : ∀ x : Icc 0 T, x.val ∈ Ioo 0 T → 0<f x)
    (x : ℝ) (hx : x∈Ioc 0 T) : 0<prim hT f x := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((extend_cont hT f).intervalIntegrable _ _) _ hx.1
  intro t ht
  exact (extend_on_phase hT f ⟨t,⟨ht.1.le,ht.2.le.trans hx.2⟩⟩).symm ▸
    hf ⟨t,⟨ht.1.le,ht.2.le.trans hx.2⟩⟩ ⟨ht.1,ht.2.trans_le hx.2⟩

theorem Inv_negative {T : ℝ} (hT : 0≤T) (f : Phase T)
    (hf : ∀ x : Icc 0 T, x.val ∈ Ioo 0 T → 0<f x)
    (x : Icc 0 T) (hx : x.val<T) : Inv hT f x<0 := by
  change -(∫ y in x.val..T, prim hT f y)<0
  apply neg_neg_of_pos
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((prim_cont hT f).intervalIntegrable _ _) _ hx
  intro y hy
  exact positive_prim hT f hf y ⟨x.prop.1.trans_lt hy.1,hy.2.le⟩

theorem pin_scale {T : ℝ} (p : ℝ) (hp : 0≤p) (c : ℝ) (hc : 0≤c) (f : Phase T) :
    pin p hp (c • f)=(c^p*c) • pin p hp f := by
  ext x
  change |c*f x|^p*(c*f x)=(c^p*c)*(|f x|^p*f x)
  rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]
  ring

noncomputable def scaled {T : ℝ} (ε : ℝ) (v : ℕ→Phase T) (i : ℕ) : Phase T :=
  (ε^i)⁻¹ • v i

theorem restore {T : ℝ} (ε : ℝ) (he : 0<ε) (v : ℕ→Phase T) (i : ℕ) :
    ε^i • scaled ε v i=v i := by
  unfold scaled
  rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ he.ne'),one_smul]

theorem source_scales {T : ℝ} (p : ℝ) (hp : 0≤p) (L i : ℕ)
    (hi : 1 ≤ i) (ε : ℝ) (he : 0<ε) (v : ℕ→Phase T) :
    ε • (v (i-1)+v (i+1)-degree L i • v i)-pin p hp (v i) =
      ε^i • (scaled ε v (i-1)+ε^2 • scaled ε v (i+1) -
        (ε*degree L i) • scaled ε v i-(ε^i)^p • pin p hp (scaled ε v i)) := by
  have h1 : ε • v (i-1)=ε^i • scaled ε v (i-1) := by
    rw [←restore ε he v (i-1),smul_smul]
    congr 1
    rw [←pow_succ',show i-1+1=i by omega]
  have h2 : ε • v (i+1)=ε^i • (ε^2 • scaled ε v (i+1)) := by
    rw [←restore ε he v (i+1),smul_smul,smul_smul,pow_succ,pow_two]
    congr 1; ring
  have h3 : ε • (degree L i • v i)=ε^i • ((ε*degree L i) • scaled ε v i) := by
    rw [←restore ε he v i,smul_smul,smul_smul,smul_smul]
    congr 1; ring
  have h4 : pin p hp (v i)=ε^i • ((ε^i)^p • pin p hp (scaled ε v i)) := by
    rw [←restore ε he v i,pin_scale p hp _ (by positivity),smul_smul,mul_comm]
  simp only [smul_sub,smul_add]
  rw [h1,h2,h3,h4]

theorem normalized_exact_equation {T : ℝ} (hT : 0≤T) {L : ℕ} (p : ℝ) (hp : 0≤p)
    {ε ν : ℝ} (he : 0<ε) (v : ℕ→Phase T) (h : integralChain hT L p hp ε ν v)
    (i : ℕ) (hi : 1 ≤ i) (hL : i≤L) :
    scaled ε v i = (ν^2)⁻¹ • invCLM hT (scaled ε v (i-1)+ε^2 • scaled ε v (i+1) -
      (ε*degree L i) • scaled ε v i - (ε^i)^p • pin p hp (scaled ε v i)) := by
  have hV := h.2 i hi hL
  rw [source_scales p hp L i hi ε he v,map_smul,smul_smul] at hV
  change (ε^i)⁻¹ • v i = _
  rw [hV,smul_smul]
  have he' : (ε^i)⁻¹*((ν^2)⁻¹*ε^i)=(ν^2)⁻¹ := by
    rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ he.ne'),mul_one]
  rw [he']

theorem vanish_smul {T : ℝ} {l : Filter ℝ} (c : ℝ→ℝ) (g : ℝ→Phase T)
    (hc : Tendsto c l (𝓝 0)) (M : ℝ) (hg : ∀ᶠ x in l, ‖g x‖≤M) :
    Tendsto (fun x => c x • g x) l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => ‖c x‖*M) ?_ ?_
  · filter_upwards [hg] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · simpa using hc.norm.mul_const M

theorem eventually_all_le {p : ℕ→ℝ→Prop} {l : Filter ℝ} (L : ℕ)
    (h : ∀ i≤L, ∀ᶠ ε in l, p i ε) : ∀ᶠ ε in l, ∀ i≤L, p i ε := by
  classical
  induction L with
  | zero =>
    filter_upwards [h 0 le_rfl] with ε hε i hi
    simpa [Nat.eq_zero_of_le_zero hi] using hε
  | succ L ih =>
    filter_upwards [ih (fun i hi => h i (hi.trans (Nat.le_succ _))),h (L+1) le_rfl] with ε ha hb i hi
    rcases eq_or_lt_of_le hi with rfl|hh
    · exact hb
    · exact ha i (Nat.le_of_lt_succ hh)

noncomputable def coefficient {T : ℝ} (hT : 0≤T) (ν0 : ℝ) (v0 : Phase T) : ℕ→Phase T
  | 0 => v0
  | i+1 => (ν0^2)⁻¹ • invCLM hT (coefficient hT ν0 v0 i)

theorem norm_near_of_tendsto {T : ℝ} (g : ℝ→Phase T) (z : Phase T)
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 z)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖g ε‖≤‖z‖+1 :=
  (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖g ε‖<‖z‖+1 from
    hg.norm (gt_mem_nhds (by linarith : ‖z‖<‖z‖+1))).mono fun x hx => hx.le

theorem normalized_tail_limit {T : ℝ} (hT : 0≤T) {L : ℕ} (p : ℝ) (hp : 0<p)
    (ν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0)
    (v : ℝ→ℕ→Phase T) (v0 : Phase T)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => v ε 0) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ i : ℕ, 1 ≤ i → i ≤ L → Tendsto (fun ε => v ε i) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hChain : ∀ᶠ ε in 𝓝[>] (0:ℝ), integralChain hT L p hp.le ε (ν ε) (v ε)) :
    ∀ i : ℕ, i ≤ L → Tendsto (fun ε => scaled ε (v ε) i) (𝓝[>] (0:ℝ))
      (𝓝 (coefficient hT ν0 v0 i)) := by
  let l := 𝓝[>] (0:ℝ)
  have hε : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hεPos : ∀ᶠ ε in l, 0<ε := self_mem_nhdsWithin
  let C := T^2/((ν0/2)^2)+1
  have hC : 0<C := by dsimp [C]; positivity
  have hνp : ∀ᶠ ε in l, ν0/2<ν ε := hν (lt_mem_nhds (by linarith))
  have hSmallE : ∀ᶠ ε in l, 4*C*ε<1 :=
    (hε.const_mul (4*C)) (by simpa using gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hSmallPin (i : ℕ) (hi : 1 ≤ i) (hiL : i≤L) :
      ∀ᶠ ε in l, C*(2*ε+‖v ε i‖^p)≤1/2 := by
    have hpow := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (hv i hi hiL).norm
    have hpow' : Tendsto (fun ε => ‖v ε i‖^p) l (𝓝 0) := by simpa [Real.zero_rpow hp.ne'] using hpow
    have hlim := ((hε.const_mul 2).add hpow').const_mul C
    have hlim' : Tendsto (fun ε => C*(2*ε+‖v ε i‖^p)) l (𝓝 0) := by simpa using hlim
    exact hlim' (Iic_mem_nhds (by norm_num))
  have hSmallAll : ∀ᶠ ε in l, ∀ i : ℕ, 1 ≤ i → i≤L → C*(2*ε+‖v ε i‖^p)≤1/2 := by
    apply (eventually_all_le (p:=fun i ε => 1 ≤ i → C*(2*ε+‖v ε i‖^p)≤1/2) L
      (fun i hL => ?_)).mono
    · intro ε he i hi hI
      exact he i hI hi
    · by_cases hi : 1 ≤ i
      · exact (hSmallPin i hi hL).mono (fun _ h _ => h)
      · exact Eventually.of_forall (fun _ h => (hi h).elim)
  have hb : ∀ i : ℕ, i≤L+1 → ∃ M : ℝ, 0≤M ∧ ∀ᶠ ε in l, ‖scaled ε (v ε) i‖≤M := by
    intro i hi
    by_cases hi' : i≤L
    · refine ⟨(‖v0‖+1)*(4*C)^i,by positivity,?_⟩
      filter_upwards [hεPos,hνp,hSmallE,hSmallAll,hChain,norm_near_of_tendsto _ _ hv0]
        with ε he hνe heC hS hI hvb
      have hf : 0<ν ε := by linarith
      have hf2 := pow_le_pow_left₀ (show 0≤ν0/2 by positivity) (le_of_lt hνe) 2
      have hCbound : T^2/(ν ε)^2≤C :=
        ((div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) hf2).trans
          (by dsimp [C]; linarith))
      have hmod := actual_nonlinear_tail_bound hT hp.le he hf hC heC hCbound (v ε) hI hS i hi'
      have hmod' := hmod.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hvb (by positivity)) (by positivity))
      unfold scaled
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(ε^i)⁻¹),←div_eq_inv_mul]
      exact (div_le_iff₀ (pow_pos he i)).2 hmod'
    · have hi'' : i=L+1 := by omega
      refine ⟨0,le_rfl,?_⟩
      filter_upwards [hChain] with ε hh
      rw [hi'',scaled,hh.1,smul_zero,norm_zero]
  have pinB (i : ℕ) (hi : i≤L+1) :
      ∃ M : ℝ, ∀ᶠ ε in l, ‖pin p hp.le (scaled ε (v ε) i)‖≤M := by
    obtain ⟨M,hM,hM'⟩ := hb i hi
    refine ⟨M^p*M,?_⟩
    filter_upwards [hM'] with ε he
    exact (pin_norm p hp.le _).trans (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) he hp.le) he
      (norm_nonneg _) (Real.rpow_nonneg hM _))
  have zterm (i : ℕ) (hi : 1 ≤ i) (hL : i≤L) :
      Tendsto (fun ε => ε^2 • scaled ε (v ε) (i+1)) l (𝓝 (0:Phase T)) ∧
      Tendsto (fun ε => (ε*degree L i) • scaled ε (v ε) i) l (𝓝 (0:Phase T)) ∧
      Tendsto (fun ε => (ε^i)^p • pin p hp.le (scaled ε (v ε) i)) l (𝓝 (0:Phase T)) := by
    obtain ⟨M1,_,hM1⟩ := hb (i+1) (by omega)
    obtain ⟨M2,_,hM2⟩ := hb i (by omega)
    obtain ⟨M3,hM3⟩ := pinB i (by omega)
    have h1 : Tendsto (fun ε : ℝ => ε^2) l (𝓝 0) := by simpa using hε.pow 2
    have h2 : Tendsto (fun ε : ℝ => ε*degree L i) l (𝓝 0) := by simpa using hε.mul_const (degree L i)
    have hIp : Tendsto (fun ε : ℝ => ε^i) l (𝓝 0) := by simpa [zero_pow (by omega : i≠0)] using hε.pow i
    have h3 : Tendsto (fun ε : ℝ => (ε^i)^p) l (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using
        (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hIp
    exact ⟨vanish_smul _ _ h1 M1 hM1,vanish_smul _ _ h2 M2 hM2,vanish_smul _ _ h3 M3 hM3⟩
  intro i hL
  induction i with
  | zero => simpa [scaled,coefficient] using hv0
  | succ i ih =>
    have hprev := ih (by omega)
    have ⟨h1,h2,h3⟩ := zterm (i+1) (by omega) hL
    have lim := ((hprev.add h1).sub h2).sub h3
    have lim' := (invCLM hT).continuous.continuousAt.tendsto.comp lim
    have hν' := (hν.pow 2).inv₀ (pow_ne_zero 2 hν0.ne')
    have ht := hν'.smul lim'
    have heq : ∀ᶠ ε in l, scaled ε (v ε) (i+1) =
      ((ν ε)^2)⁻¹ • invCLM hT (scaled ε (v ε) i+
        ε^2 • scaled ε (v ε) (i+1+1)-(ε*degree L (i+1)) • scaled ε (v ε) (i+1)-
        (ε^(i+1))^p • pin p hp.le (scaled ε (v ε) (i+1))) := by
      filter_upwards [hεPos,hChain] with ε he hh
      exact normalized_exact_equation hT p hp.le he (v ε) hh (i+1) (by omega) hL
    have ht' := ht.congr' (heq.mono fun _ h => h.symm)
    simpa [coefficient,Function.comp_def] using ht'


structure ClassicalProfile (T : ℝ) where
  q : ℝ → ℝ
  dq : ℝ → ℝ
  ddq : Phase T
  hd : ∀ x ∈ Icc 0 T, HasDerivAt q (dq x) x
  hdd : ∀ x : Icc 0 T, HasDerivAt dq (ddq x) x.val

noncomputable def classicalVal {T : ℝ} (g : ClassicalProfile T) : Phase T :=
  ⟨fun x => g.q x.val, (HasDerivAt.continuousOn g.hd).comp_continuous
    continuous_subtype_val (fun x => x.prop)⟩

noncomputable def classicalDVal {T : ℝ} (g : ClassicalProfile T) : Phase T :=
  ⟨fun x => g.dq x.val, (HasDerivAt.continuousOn (f:=g.dq)
    (f':=fun y => if h : y∈Icc 0 T then g.ddq ⟨y,h⟩ else 0)
    (s:=Icc 0 T) (fun y hy => by simpa only [dif_pos hy] using g.hdd ⟨y,hy⟩)).comp_continuous
      continuous_subtype_val (fun x => x.prop)⟩

def PhysicalHalf {T : ℝ} (L : ℕ) (k ε ν : ℝ) (f : ℕ→ClassicalProfile T) : Prop :=
  classicalVal (f (L+1))=0 ∧
  ∀ i : ℕ, 1 ≤ i → i≤L →
    (f i).q T=0 ∧ (f i).dq 0=0 ∧
    ∀ x : Icc 0 T, ν^2*(f i).ddq x + |(f i).q x.val|^(2*k-2)*(f i).q x.val =
       ε*((f (i-1)).q x.val+(f (i+1)).q x.val-degree L i*(f i).q x.val)

theorem physical_to_integral_chain {T : ℝ} (hT : 0≤T) {L : ℕ}
    {k ε ν : ℝ} (hk : 1<k) (hν : 0<ν) (f : ℕ→ClassicalProfile T)
    (h : PhysicalHalf L k ε ν f) :
    integralChain hT L (2*k-2) (by linarith) ε ν (fun i => classicalVal (f i)) := by
  refine ⟨h.1,?_⟩
  intro i hi hL
  have ho := h.2 i hi hL
  let v (i : ℕ) := classicalVal (f i)
  let G : Phase T := ε • (v (i-1)+v (i+1)-degree L i • v i) - pin (2*k-2) (by linarith) (v i)
  have hdd : (f i).ddq=(ν^2)⁻¹ • G := by
    ext x
    change (f i).ddq x = (ν^2)⁻¹ *
      (ε*((f (i-1)).q x.val+(f (i+1)).q x.val-degree L i*(f i).q x.val) -
        |(f i).q x.val|^(2*k-2)*(f i).q x.val)
    have h₁ := ho.2.2 x
    rw [←div_eq_inv_mul,eq_div_iff (pow_ne_zero 2 hν.ne')]
    linarith only [h₁]
  have h2 (x : ℝ) (hx : x∈Icc 0 T) : HasDerivAt (f i).dq (extend hT ((ν^2)⁻¹ • G) x) x := by
    rw [show extend hT ((ν^2)⁻¹ • G) x = (((ν^2)⁻¹ • G):Phase T) ⟨x,hx⟩ from
      extend_on_phase hT _ ⟨x,hx⟩,←hdd]
    exact (f i).hdd ⟨x,hx⟩
  have repr := ND_unique hT ((ν^2)⁻¹ • G) (f i).q (f i).dq ho.1 ho.2.1 (f i).hd h2
  change v i = (ν^2)⁻¹ • invCLM hT G
  rw [←map_smul]
  ext x
  exact repr x.val x.prop

theorem coefficient_alternating {T : ℝ} (hT : 0<T) (ν0 : ℝ) (hν : 0<ν0)
    (v0 : Phase T) (hv0 : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x) :
    ∀ i : ℕ, ∀ x : Icc 0 T, x.val∈Ioo 0 T →
      0<(-1:ℝ)^i*coefficient hT.le ν0 v0 i x := by
  intro i
  induction i with
  | zero => simpa [coefficient] using hv0
  | succ i ih =>
    intro x hx
    let v := coefficient hT.le ν0 v0 i
    let z : Phase T := (-1:ℝ)^i • v
    have hz (y : Icc 0 T) (hy : y.val∈Ioo 0 T) : 0<z y := ih y hy
    have hn := Inv_negative hT.le z hz x hx.2
    rw [show Inv hT.le z = (-1:ℝ)^i • Inv hT.le v by exact Inv_scale _ _ _] at hn
    change (-1:ℝ)^i*Inv hT.le v x<0 at hn
    change 0<(-1:ℝ)^(i+1)*((ν0^2)⁻¹*Inv hT.le v x)
    rw [pow_succ]
    have hh := mul_neg_of_pos_of_neg (by positivity : 0<(ν0^2)⁻¹) hn
    nlinarith only [hh]

theorem actual_physical_breather_tail {T : ℝ} (hT : 0<T) (L : ℕ) (k : ℝ) (hk : 1<k)
    (ν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0) (profiles : ℝ→ℕ→ClassicalProfile T)
    (v0 : Phase T) (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => classicalVal (profiles ε 0)) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ i : ℕ, 1 ≤ i → i≤L →
      Tendsto (fun ε => classicalVal (profiles ε i)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ᶠ ε in 𝓝[>] (0:ℝ), PhysicalHalf L k ε (ν ε) (profiles ε)) :
    ∀ i : ℕ, i≤L →
      Tendsto (fun ε => (ε^i)⁻¹ • classicalVal (profiles ε i)) (𝓝[>] (0:ℝ))
        (𝓝 (coefficient hT.le ν0 v0 i)) ∧
      (∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<(-1:ℝ)^i*coefficient hT.le ν0 v0 i x) := by
  have hνP : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ν ε := hν (lt_mem_nhds hν0)
  have hc : ∀ᶠ ε in 𝓝[>] (0:ℝ), integralChain hT.le L (2*k-2) (by linarith : 0≤2*k-2)
      ε (ν ε) (fun i => classicalVal (profiles ε i)) := by
    filter_upwards [hνP,hODE] with ε hpos hode
    exact physical_to_integral_chain hT.le hk hpos _ hode
  have ht := normalized_tail_limit hT.le (2*k-2) (by linarith) ν ν0 hν0 _ v0 hν hv0 hv hc
  intro i hi
  exact ⟨ht i hi,coefficient_alternating hT ν0 hν0 v0 hv0pos i⟩



noncomputable def Prim {T : ℝ} (hT : 0≤T) (f : Phase T) : Phase T :=
  ⟨fun x => prim hT f x.val, (prim_cont hT f).comp continuous_subtype_val⟩

theorem primNorm {T : ℝ} (hT : 0≤T) (f : Phase T) : ‖Prim hT f‖ ≤ T*‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖∫ t in 0..x.val, extend hT f t‖≤_
  have hx := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=x.val)
    (fun t _ => ContinuousMap.norm_coe_le_norm f (Set.projIcc 0 T hT t))
  rw [sub_zero,abs_of_nonneg x.prop.1] at hx
  unfold extend
  linarith only [hx,mul_le_mul_of_nonneg_left x.prop.2 (norm_nonneg f)]

noncomputable def primCLM {T : ℝ} (hT : 0≤T) : Phase T →L[ℝ] Phase T :=
  ({ toFun := Prim hT
     map_add' := fun f g => ContinuousMap.ext fun x => prim_add hT f g x.val
     map_smul' := fun c f => ContinuousMap.ext fun x => prim_scale hT c f x.val } :
     Phase T →ₗ[ℝ] Phase T).mkContinuous T (primNorm hT)

theorem normalized_ddq {T : ℝ} {L : ℕ} {k ε ν : ℝ} (hk : 1<k) (hν : 0<ν) (he : 0<ε)
    (f : ℕ→ClassicalProfile T) (h : PhysicalHalf L k ε ν f)
    (i : ℕ) (hi : 1 ≤ i) (hL : i≤L) :
    (ε^i)⁻¹ • (f i).ddq =
      (ν^2)⁻¹ • (scaled ε (fun j => classicalVal (f j)) (i-1)
        + ε^2 • scaled ε (fun j => classicalVal (f j)) (i+1)
        - (ε*degree L i) • scaled ε (fun j => classicalVal (f j)) i
        - (ε^i)^(2*k-2) • pin (2*k-2) (by linarith) (scaled ε (fun j => classicalVal (f j)) i)) := by
  let v (j : ℕ) := classicalVal (f j)
  have hdd : (f i).ddq = (ν^2)⁻¹ • (ε • (v (i-1)+v (i+1)-degree L i • v i)-
      pin (2*k-2) (by linarith) (v i)) := by
    ext x
    change (f i).ddq x = (ν^2)⁻¹ *
      (ε*((f (i-1)).q x.val+(f (i+1)).q x.val-degree L i*(f i).q x.val) -
        |(f i).q x.val|^(2*k-2)*(f i).q x.val)
    rw [←div_eq_inv_mul,eq_div_iff (pow_ne_zero 2 hν.ne')]
    linarith only [(h.2 i hi hL).2.2 x]
  rw [hdd,source_scales (2*k-2) (by linarith) L i hi ε he v,smul_smul,smul_smul]
  have hc : (ε^i)⁻¹*(ν^2)⁻¹*ε^i=(ν^2)⁻¹ := by
    rw [mul_assoc,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ he.ne'),mul_one]
  rw [hc]

theorem physical_first_primitive {T : ℝ} (hT : 0≤T) (g : ClassicalProfile T)
    (h0 : g.dq 0=0) : classicalDVal g = primCLM hT g.ddq := by
  ext x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x.val)
    (show ∀ t ∈ uIcc 0 x.val, HasDerivAt g.dq (extend hT g.ddq t) t from fun t ht => by
      rw [uIcc_of_le x.prop.1] at ht
      let y : Icc 0 T := ⟨t,⟨ht.1,ht.2.trans x.prop.2⟩⟩
      rw [show extend hT g.ddq t=g.ddq y from extend_on_phase _ _ y]
      exact g.hdd y)
    ((extend_cont hT g.ddq).intervalIntegrable _ _)
  change g.dq x.val = ∫ t in 0..x.val, extend hT g.ddq t
  simpa only [h0,sub_zero] using h.symm

theorem norm_eventually_of_limit {T : ℝ} (f : ℝ→Phase T) (z : Phase T)
    (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z)) : ∃ M : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖f ε‖≤M :=
  ⟨‖z‖+1,norm_near_of_tendsto f z hf⟩

theorem actual_physical_breather_C2 {T : ℝ} (hT : 0<T) (L : ℕ) (k : ℝ) (hk : 1<k)
    (ν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0) (profiles : ℝ→ℕ→ClassicalProfile T)
    (v0 : Phase T) (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => classicalVal (profiles ε 0)) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ i : ℕ, 1 ≤ i → i≤L →
      Tendsto (fun ε => classicalVal (profiles ε i)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ᶠ ε in 𝓝[>] (0:ℝ), PhysicalHalf L k ε (ν ε) (profiles ε)) :
    ∀ i : ℕ, 1 ≤ i → i≤L →
      let w := coefficient hT.le ν0 v0
      Tendsto (fun ε => (ε^i)⁻¹ • classicalVal (profiles ε i)) (𝓝[>] (0:ℝ)) (𝓝 (w i)) ∧
      Tendsto (fun ε => (ε^i)⁻¹ • classicalDVal (profiles ε i)) (𝓝[>] (0:ℝ))
        (𝓝 (primCLM hT.le ((ν0^2)⁻¹ • w (i-1)))) ∧
      Tendsto (fun ε => (ε^i)⁻¹ • (profiles ε i).ddq) (𝓝[>] (0:ℝ))
        (𝓝 ((ν0^2)⁻¹ • w (i-1))) ∧
      (∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<(-1:ℝ)^i*w i x) := by
  let l := 𝓝[>] (0:ℝ)
  let p := 2*k-2
  have hp : 0<p := by dsimp [p]; linarith
  let S (i : ℕ) (ε : ℝ) := scaled ε (fun j => classicalVal (profiles ε j)) i
  let w := coefficient hT.le ν0 v0
  have h0 := actual_physical_breather_tail hT L k hk ν ν0 hν0 profiles v0 hv0pos hν hv0 hv hODE
  have hε : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hεp : ∀ᶠ ε in l, 0<ε := self_mem_nhdsWithin
  have hvp : ∀ᶠ ε in l, 0<ν ε := hν (lt_mem_nhds hν0)
  have hNext (i : ℕ) (hi : i≤L+1) : ∃ M : ℝ, ∀ᶠ ε in l, ‖S i ε‖≤M := by
    by_cases hL : i≤L
    · exact norm_eventually_of_limit _ _ (h0 i hL).1
    · have h : i=L+1 := by omega
      refine ⟨0,?_⟩
      filter_upwards [hODE] with ε he
      unfold S scaled
      rw [h]
      change ‖(ε^(L+1))⁻¹ • classicalVal (profiles ε (L+1))‖≤0
      rw [he.1,smul_zero,norm_zero]
  intro i hi hL
  have hPrev : Tendsto (S (i-1)) l (𝓝 (w (i-1))) := (h0 _ (by omega)).1
  obtain ⟨M1,hM1⟩ := hNext (i+1) (by omega)
  obtain ⟨M2,hM2⟩ := hNext i (by omega)
  have hM3 : ∀ᶠ ε in l, ‖pin p hp.le (S i ε)‖≤M2^p*M2 := by
    filter_upwards [hM2] with ε hM
    exact (pin_norm p hp.le _).trans
      (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hM hp.le) hM (norm_nonneg _)
        (Real.rpow_nonneg ((norm_nonneg _).trans hM) _))
  have h1 : Tendsto (fun ε : ℝ => ε^2) l (𝓝 0) := by simpa using hε.pow 2
  have h2 : Tendsto (fun ε : ℝ => ε*degree L i) l (𝓝 0) := by simpa using hε.mul_const (degree L i)
  have hIp : Tendsto (fun ε : ℝ => ε^i) l (𝓝 0) := by simpa [zero_pow (by omega : i≠0)] using hε.pow i
  have h3 : Tendsto (fun ε : ℝ => (ε^i)^p) l (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hIp
  have hForce := (((hPrev.add (vanish_smul _ _ h1 M1 hM1)).sub
    (vanish_smul _ _ h2 M2 hM2)).sub (vanish_smul _ _ h3 _ hM3))
  have hTime := (hν.pow 2).inv₀ (pow_ne_zero _ hν0.ne')
  have hTimeForce := hTime.smul hForce
  have hdd : Tendsto (fun ε => (ε^i)⁻¹ • (profiles ε i).ddq) l
      (𝓝 ((ν0^2)⁻¹ • w (i-1))) := by
    have hh : Tendsto (fun ε => (ε^i)⁻¹ • (profiles ε i).ddq) l
        (𝓝 ((ν0^2)⁻¹ • (w (i-1) + 0 - 0 - 0))) := by
      apply hTimeForce.congr'
      filter_upwards [hεp,hvp,hODE] with ε he hv heq
      exact (normalized_ddq hk hv he (profiles ε) heq i hi hL).symm
    simpa using hh
  have hd : Tendsto (fun ε => (ε^i)⁻¹ • classicalDVal (profiles ε i)) l
      (𝓝 (primCLM hT.le ((ν0^2)⁻¹ • w (i-1)))) := by
    apply ((primCLM hT.le).continuous.continuousAt.tendsto.comp hdd).congr'
    filter_upwards [hODE] with ε heq
    change primCLM hT.le ((ε^i)⁻¹ • (profiles ε i).ddq)=(ε^i)⁻¹ • classicalDVal (profiles ε i)
    rw [physical_first_primitive hT.le (profiles ε i) (heq.2 i hi hL).2.1,map_smul]
  exact ⟨(h0 i hL).1,hd,hdd,(h0 i hL).2⟩

theorem coefficient_simple_at_turn {T : ℝ} (hT : 0<T) (ν0 : ℝ) (hν0 : 0<ν0)
    (v0 : Phase T) (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x) (i : ℕ) :
    let f := coefficient hT.le ν0 v0 i
    let w : ℝ → ℝ := fun x => (ν0^2)⁻¹*invFun hT.le f x
    w T=0 ∧ HasDerivAt w ((ν0^2)⁻¹*prim hT.le f T) T ∧
      (-1:ℝ)^(i+1)*((ν0^2)⁻¹*prim hT.le f T)<0 := by
  let f := coefficient hT.le ν0 v0 i
  let z : Phase T := (-1:ℝ)^i • f
  have hz (x : Icc 0 T) (hx : x.val∈Ioo 0 T) : 0<z x :=
    coefficient_alternating hT ν0 hν0 v0 hv0pos i x hx
  have hh := positive_prim hT.le z hz T ⟨hT,le_rfl⟩
  change 0<prim hT.le ((-1:ℝ)^i • f) T at hh
  rw [prim_scale] at hh
  dsimp only
  refine ⟨by simp [invFun],(invFun_deriv _ _ _).const_mul _,?_⟩
  have hp := mul_pos (show 0<(ν0^2)⁻¹ by positivity) hh
  rw [pow_succ]
  change ((-1:ℝ)^i*(-1))*((ν0^2)⁻¹*prim hT.le f T)<0
  nlinarith only [hp]



def ClassicalProfile.zero (T : ℝ) : ClassicalProfile T :=
  ⟨fun _ => 0,fun _ => 0,0,fun x _ => hasDerivAt_const x _,
    fun x => hasDerivAt_const x.val _⟩

theorem classicalVal_zero (T : ℝ) : classicalVal (ClassicalProfile.zero T)=0 := by
  ext x; rfl

def leftHalf {T : ℝ} (c : ℕ) (f : ℕ→ClassicalProfile T) (i : ℕ) : ClassicalProfile T :=
  if i≤c then f (c-i) else ClassicalProfile.zero T

def rightHalf {T : ℝ} (N c : ℕ) (f : ℕ→ClassicalProfile T) (i : ℕ) : ClassicalProfile T :=
  if c+i≤N then f (c+i) else ClassicalProfile.zero T

def degreeFull (N j : ℕ) : ℝ := if j=0 ∨ j=N then 1 else 2

def leftForce {T : ℝ} (f : ℕ→ClassicalProfile T) (j : ℕ) (x : ℝ) : ℝ :=
  if j=0 then 0 else (f (j-1)).q x

def rightForce {T : ℝ} (N : ℕ) (f : ℕ→ClassicalProfile T) (j : ℕ) (x : ℝ) : ℝ :=
  if j=N then 0 else (f (j+1)).q x

def PhysicalPath {T : ℝ} (N c : ℕ) (k ε ν : ℝ) (f : ℕ→ClassicalProfile T) : Prop :=
  ∀ j : ℕ, j≤N → j≠c → (f j).q T=0 ∧ (f j).dq 0=0 ∧
    ∀ x : Icc 0 T, ν^2*(f j).ddq x + |(f j).q x.val|^(2*k-2)*(f j).q x.val =
       ε*(leftForce f j x.val+rightForce N f j x.val-degreeFull N j*(f j).q x.val)

theorem full_path_left {T : ℝ} {N c : ℕ} {k ε ν : ℝ} (hc : c≤N)
    (f : ℕ→ClassicalProfile T) (h : PhysicalPath N c k ε ν f) :
    PhysicalHalf c k ε ν (leftHalf c f) := by
  refine ⟨by simp [leftHalf,classicalVal_zero],?_⟩
  intro i hi hI
  have hr := h (c-i) (by omega) (by omega)
  simp only [leftHalf,if_pos hI]
  refine ⟨hr.1,hr.2.1,?_⟩
  intro x
  have har : c-i≠N := by omega
  have hp : i-1≤c := by omega
  have hl : c-(i-1)=c-i+1 := by omega
  rw [hr.2.2 x,rightForce,if_neg har,if_pos hp,hl]
  by_cases hE : i=c
  · subst i
    simp [degree,degreeFull,leftForce,ClassicalProfile.zero]
  · have hz : c-i≠0 := by omega
    have he : i+1≤c := by omega
    have hidx : c-(i+1)=c-i-1 := by omega
    rw [leftForce,if_neg hz,if_pos he,hidx]
    simp [degree,degreeFull,hE,hz,har,add_comm]

theorem full_path_right {T : ℝ} {N c : ℕ} {k ε ν : ℝ} (hc : c≤N)
    (f : ℕ→ClassicalProfile T) (h : PhysicalPath N c k ε ν f) :
    PhysicalHalf (N-c) k ε ν (rightHalf N c f) := by
  refine ⟨by simp [rightHalf,show ¬ c+(N-c+1)≤N by omega,classicalVal_zero],?_⟩
  intro i hi hI
  have hJ : c+i≤N := by omega
  have hr := h (c+i) hJ (by omega)
  simp only [rightHalf,if_pos hJ]
  refine ⟨hr.1,hr.2.1,?_⟩
  intro x
  have hz : c+i≠0 := by omega
  have hp : c+(i-1)≤N := by omega
  have hl : c+(i-1)=c+i-1 := by omega
  rw [hr.2.2 x,leftForce,if_neg hz,if_pos hp,hl]
  by_cases hE : i=N-c
  · have hix : c+i=N := by omega
    have hjx : ¬ c+(i+1)≤N := by omega
    rw [rightForce,if_pos hix,if_neg hjx]
    rw [show degreeFull N (c+i)=1 by exact if_pos (Or.inr hix),show degree (N-c) i=1 by exact if_pos hE]
    simp [ClassicalProfile.zero]
  · have hz' : c+i≠N := by omega
    have he : c+(i+1)≤N := by omega
    rw [rightForce,if_neg hz',if_pos he]
    rw [show degreeFull N (c+i)=2 by exact if_neg (not_or_intro hz hz'),
      show degree (N-c) i=2 by exact if_neg hE]
    simp [Nat.add_assoc]

def C2Tail {T : ℝ} (hT : 0≤T) (ν0 : ℝ) (v0 : Phase T)
    (f : ℝ→ClassicalProfile T) (i : ℕ) : Prop :=
  let w := coefficient hT ν0 v0
  Tendsto (fun ε => (ε^i)⁻¹ • classicalVal (f ε)) (𝓝[>] (0:ℝ)) (𝓝 (w i)) ∧
  Tendsto (fun ε => (ε^i)⁻¹ • classicalDVal (f ε)) (𝓝[>] (0:ℝ))
    (𝓝 (primCLM hT ((ν0^2)⁻¹ • w (i-1)))) ∧
  Tendsto (fun ε => (ε^i)⁻¹ • (f ε).ddq) (𝓝[>] (0:ℝ))
    (𝓝 ((ν0^2)⁻¹ • w (i-1))) ∧
  (∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<(-1:ℝ)^i*w i x)

theorem actual_all_finite_chain_breather_tails {T : ℝ} (hT : 0<T) {N c : ℕ} (hc : c≤N)
    (k : ℝ) (hk : 1<k) (ν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0)
    (profiles : ℝ→ℕ→ClassicalProfile T)
    (v0 : Phase T) (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => classicalVal (profiles ε c)) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ j : ℕ, j≤N → j≠c →
      Tendsto (fun ε => classicalVal (profiles ε j)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ᶠ ε in 𝓝[>] (0:ℝ), PhysicalPath N c k ε (ν ε) (profiles ε)) :
    ∀ j : ℕ, j≤N → j≠c →
      C2Tail hT.le ν0 v0 (fun ε => profiles ε j) (if j<c then c-j else j-c) := by
  intro j hJ hj
  by_cases hl : j<c
  · let d := c-j
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdL : d≤c := by dsimp [d]; omega
    have h0 : Tendsto (fun ε => classicalVal (leftHalf c (profiles ε) 0)) (𝓝[>] (0:ℝ)) (𝓝 v0) := by
      simpa [leftHalf] using hv0
    have hAway (i : ℕ) (hi : 1 ≤ i) (hI : i≤c) :
        Tendsto (fun ε => classicalVal (leftHalf c (profiles ε) i)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simp only [leftHalf,if_pos hI]
      exact hv (c-i) (by omega) (by omega)
    have hL := actual_physical_breather_C2 hT c k hk ν ν0 hν0 _ v0 hv0pos hν h0 hAway
      (hODE.mono fun ε he => full_path_left hc (profiles ε) he) d hd hdL
    have hix : c-d=j := by dsimp [d]; omega
    simpa only [C2Tail,if_pos hl,leftHalf,if_pos hdL,hix] using hL
  · let d := j-c
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdL : d≤N-c := by dsimp [d]; omega
    have h0 : Tendsto (fun ε => classicalVal (rightHalf N c (profiles ε) 0)) (𝓝[>] (0:ℝ)) (𝓝 v0) := by
      simpa [rightHalf,hc] using hv0
    have hAway (i : ℕ) (hi : 1 ≤ i) (hI : i≤N-c) :
        Tendsto (fun ε => classicalVal (rightHalf N c (profiles ε) i)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simp only [rightHalf,if_pos (show c+i≤N by omega)]
      exact hv (c+i) (by omega) (by omega)
    have hR := actual_physical_breather_C2 hT (N-c) k hk ν ν0 hν0 _ v0 hv0pos hν h0 hAway
      (hODE.mono fun ε he => full_path_right hc (profiles ε) he) d hd hdL
    have hix : c+d=j := by dsimp [d]; omega
    simpa only [C2Tail,if_neg hl,rightHalf,if_pos (show c+d≤N by omega),hix,if_pos hJ] using hR

theorem actual_coefficient_ODE {T : ℝ} (hT : 0≤T) (ν0 : ℝ) (hν0 : 0<ν0)
    (v0 : Phase T) (i : ℕ) :
    let f := coefficient hT ν0 v0 i
    let w : ℝ → ℝ := fun x => (ν0^2)⁻¹*invFun hT f x
    w T=0 ∧ deriv w 0=0 ∧ (∀ x : Icc 0 T, w x.val = coefficient hT ν0 v0 (i+1) x) ∧
      ∀ x : Icc 0 T, ν0^2*deriv (deriv w) x.val=f x := by
  let f := coefficient hT ν0 v0 i
  let w : ℝ→ℝ := fun x => (ν0^2)⁻¹*invFun hT f x
  have hder (x : ℝ) : HasDerivAt w ((ν0^2)⁻¹ * prim hT f x) x :=
    (invFun_deriv hT f x).const_mul _
  have hEq : deriv w = fun x => (ν0^2)⁻¹ * prim hT f x := funext fun x => (hder x).deriv
  refine ⟨by simp [invFun],by rw [hEq]; simp [prim],fun _ => rfl,?_⟩
  intro x
  rw [hEq,((prim_deriv hT f x.val).const_mul ((ν0^2)⁻¹)).deriv,extend_on_phase]
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hν0.ne'),one_mul]

end HairerBreather

