import HairerBreather
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter MeasureTheory
open scoped Topology Interval BigOperators
namespace HairerBreatherParam
open HairerBreather

theorem derivative_pinning (p : ℝ) (hp : 0<p) (q : ℝ) :
    HasDerivAt (fun x : ℝ => |x|^p*x) ((p+1)*|q|^p) q := by
  rcases lt_trichotomy q 0 with hneg|rfl|hpos
  · have hpt := (Real.hasDerivAt_rpow_const (p:=p+1)
       (Or.inl (neg_pos.mpr hneg).ne')).scomp q (hasDerivAt_neg q)
    have hval : HasDerivAt (fun x : ℝ => -((-x)^(p+1))) ((p+1)*|q|^p) q := by
      convert hpt.neg using 1
      rw [abs_of_neg hneg,show p+1-1=p by ring]
      simp
    apply hval.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hneg] with x hx
    rw [abs_of_neg hx,Real.rpow_add (neg_pos.mpr hx),Real.rpow_one]
    ring
  · rw [abs_zero,Real.zero_rpow hp.ne',mul_zero,hasDerivAt_iff_tendsto_slope]
    have hcont : Tendsto (fun x : ℝ => |x|^p) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have h := ((continuous_abs.rpow_const (fun _ => Or.inr hp.le)).continuousAt
        (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
      simpa [Real.zero_rpow hp.ne'] using h
    apply hcont.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x≠0 := hx
    rw [slope_def_field]
    simp [hx0]
  · have hval : HasDerivAt (fun x : ℝ => x^(p+1)) ((p+1)*|q|^p) q := by
      convert Real.hasDerivAt_rpow_const (p:=p+1) (Or.inl hpos.ne') using 1
      rw [show p+1-1=p by ring,abs_of_pos hpos]
    apply hval.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hpos] with x hx
    rw [abs_of_pos hx,Real.rpow_add hx,Real.rpow_one]

theorem weighted_max_path_inhom {L : ℕ} {c ε A : ℝ} (hc : 1≤c) (he : 0<ε) (hsmall : 2*c*ε≤1/2)
    (hA : 0≤A)
    (x : ℕ→ℝ) (hpos : ∀ i, 0≤x i) (hstop : x (L+1)=0)
    (hrec : ∀ i : ℕ, 1 ≤ i → i ≤ L → x i ≤ c*ε*(x (i-1)+x (i+1))+A*ε^(i-1)) :
    ∀ i : ℕ, i ≤ L → x i ≤ max (x 0) (4*A)*(2*c*ε)^(i-1) := by
  let r := 2*c*ε
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := by dsimp [r] at *; linarith
  have hερ : ε≤r := by dsimp [r]; nlinarith only [hc,he,mul_nonneg (show 0≤c-1 by linarith) he.le]
  let w (i : ℕ) := x i / r^(i-1)
  let s := (Finset.range (L+1)).image w
  have hS : s.Nonempty := ⟨w 0, Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),rfl⟩⟩
  let m := s.max' hS
  have hM : ∃ j≤L, m=w j := by
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.1 (Finset.max'_mem s hS)
    exact ⟨j, by have h := Finset.mem_range.1 hj; omega,heq.symm⟩
  have hupper (i : ℕ) (hi : i≤L) : x i≤m*r^(i-1) := (div_le_iff₀ (pow_pos hr (i-1))).1
    (Finset.le_max' s _ (Finset.mem_image.2 ⟨i,Finset.mem_range.2 (by omega),rfl⟩))
  have hm0 : 0≤m := by
    have hh := hupper 0 (by omega)
    simpa using (hpos 0).trans hh
  obtain ⟨j,hj,hmj⟩ := hM
  have hMB : m≤max (x 0) (4*A) := by
    by_cases hJ : j=0
    · rw [hJ] at hmj
      simp [hmj,w]
    · have hjp : 1 ≤ j := by omega
      have hw : 0<r^(j-1) := pow_pos hr _
      have ha := hupper (j-1) (by omega)
      have hb : x (j+1)≤ m * (r^(j-1)*r) := by
        by_cases hj' : j=L
        · rw [hj',hstop]
          positivity
        · have hh := hupper (j+1) (by omega)
          rwa [show j+1-1=(j-1)+1 by omega,pow_succ] at hh
      have ha' : x (j-1)≤ m * (r^(j-1)/r) := by
        by_cases h1 : j=1
        · subst j
          simp only [Nat.reduceSub,pow_zero] at ha ⊢
          refine ha.trans ?_
          rw [one_div,←div_eq_mul_inv]
          exact (le_div_iff₀ hr).2 (by nlinarith only [mul_nonneg hm0 (sub_nonneg.mpr hr1)])
        · have heq : r^(j-1)/r = r^(j-1-1) := by
            rw [show j-1=(j-1-1)+1 by omega,pow_succ,mul_div_cancel_right₀ _ hr.ne']
            congr 1

          exact heq ▸ ha
      have hEq : x j=m*r^(j-1) := ((eq_div_iff hw.ne').1 hmj).symm
      have h1 := hrec j hjp hj
      have h2 := mul_le_mul_of_nonneg_left (add_le_add ha' hb) (by positivity : 0≤c*ε)
      have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hερ (j-1)) hA
      have hs := h1.trans (add_le_add h2 h3)
      rw [hEq] at hs
      have hcoef : c*ε*(1/r+r)≤3/4 := by
        have ht : c*ε*(1/r)=1/2 := by
          rw [←div_eq_mul_one_div,div_eq_iff hr.ne']; dsimp [r]; ring
        have ht' : c*ε*r=r^2/2 := by dsimp [r]; ring
        rw [mul_add,ht,ht']
        have hsmall' : r≤1/2 := hsmall
        have hr2 := pow_le_pow_left₀ hr.le hsmall' 2
        linarith
      have hf : m*r^(j-1)≤ ((c*ε*(1/r+r))*m + A)*r^(j-1) := by
        convert hs using 1
        ring
      have hg := le_of_mul_le_mul_right hf hw
      have hh := mul_le_mul_of_nonneg_right hcoef hm0
      exact (show m≤4*A by linarith only [hg,hh]).trans (le_max_right _ _)
  intro i hi
  exact (hupper i hi).trans (mul_le_mul_of_nonneg_right hMB (by positivity))


structure ParamJetAt {T : ℝ} (ε : ℝ)
    (v : ℝ→ℕ→ClassicalProfile T) (w : ℕ→ClassicalProfile T) : Prop where
  q : ∀ i x, HasDerivAt (fun e => (v e i).q x) ((w i).q x) ε
  dq : ∀ i x, HasDerivAt (fun e => (v e i).dq x) ((w i).dq x) ε
  ddq : ∀ i x, HasDerivAt (fun e => (v e i).ddq x) ((w i).ddq x) ε

def TangentHalf {T : ℝ} (L : ℕ) (p ε ν dν : ℝ) (v w : ℕ→ClassicalProfile T) : Prop :=
  classicalVal (w (L+1))=0 ∧
  ∀ i : ℕ, 1 ≤ i → i≤L →
    (w i).q T=0 ∧ (w i).dq 0=0 ∧
    ∀ x : Icc 0 T,
      ν^2*(w i).ddq x + 2*ν*dν*(v i).ddq x +
        (p+1)*|(v i).q x.val|^p*(w i).q x.val =
        ((v (i-1)).q x.val+(v (i+1)).q x.val-degree L i*(v i).q x.val) +
        ε*((w (i-1)).q x.val+(w (i+1)).q x.val-degree L i*(w i).q x.val)

theorem actual_differentiated_half {T : ℝ} (L : ℕ) (k : ℝ) (hk : 1<k)
    (ε : ℝ) (ν : ℝ→ℝ) (dν : ℝ) (hν : HasDerivAt ν dν ε)
    (v : ℝ→ℕ→ClassicalProfile T) (w : ℕ→ClassicalProfile T)
    (hJet : ParamJetAt ε v w)
    (hPhysical : ∀ᶠ e in 𝓝 ε, PhysicalHalf L k e (ν e) (v e)) :
    TangentHalf L (2*k-2) ε (ν ε) dν (v ε) w := by
  let p := 2*k-2
  have hp : 0<p := by dsimp[p]; linarith
  have zeroDeriv {f : ℝ→ℝ} {a : ℝ} (hf : HasDerivAt f a ε)
      (h0 : f =ᶠ[𝓝 ε] fun _ => 0) : a=0 :=
    ((hasDerivAt_const ε (0:ℝ)).congr_of_eventuallyEq h0).unique hf |>.symm
  constructor
  · ext x
    apply zeroDeriv (hJet.q (L+1) x.val)
    filter_upwards [hPhysical] with e he
    exact congrArg (fun f : Phase T => f x) he.1
  · intro i hi hL
    refine ⟨zeroDeriv (hJet.q i T) (hPhysical.mono fun e he => (he.2 i hi hL).1),
      zeroDeriv (hJet.dq i 0) (hPhysical.mono fun e he => (he.2 i hi hL).2.1),?_⟩
    intro x
    have hpder :=
      (derivative_pinning p hp ((v ε i).q x.val)).scomp ε (hJet.q i x.val)
    have hLeft := (((hν.pow 2).mul (hJet.ddq i x)).add hpder)
    have hRight0 := (((hJet.q (i-1) x.val).add (hJet.q (i+1) x.val)).sub
      ((hJet.q i x.val).const_mul (degree L i)))
    have hEq : (fun e : ℝ => (ν e)^2*(v e i).ddq x + |(v e i).q x.val|^p*(v e i).q x.val) =ᶠ[𝓝 ε]
        (fun e => e*((v e (i-1)).q x.val+(v e (i+1)).q x.val-degree L i*(v e i).q x.val)) :=
      hPhysical.mono fun e he => (he.2 i hi hL).2.2 x
    have hRight' := (hasDerivAt_id ε).mul hRight0
    have hder := (hLeft.congr_of_eventuallyEq hEq.symm).unique hRight'
    simp only [id_eq,smul_eq_mul,Nat.cast_ofNat] at hder
    dsimp [p] at *
    nlinarith only [hder]


noncomputable def delta {T : ℝ} (L i : ℕ) (v : ℕ→Phase T) : Phase T :=
  v (i-1)+v (i+1)-degree L i • v i

noncomputable def pinLinear {T : ℝ} (p : ℝ) (hp : 0≤p) (v w : Phase T) : Phase T :=
  ⟨fun x => (p+1)*|v x|^p*w x, (continuous_const.mul
    (v.continuous.abs.rpow_const (fun _ => Or.inr hp))).mul w.continuous⟩

theorem pinLinear_norm {T : ℝ} (p : ℝ) (hp : 0≤p) (v w : Phase T) :
    ‖pinLinear p hp v w‖≤(p+1)*‖v‖^p*‖w‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖(p+1)*|v x|^p*w x‖ ≤ _
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (by positivity : 0≤p+1)]
  apply mul_le_mul _ (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp
  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v x

theorem norm_delta {T : ℝ} (L i : ℕ) (v : ℕ→Phase T) :
    ‖delta L i v‖≤‖v (i-1)‖+‖v (i+1)‖+2*‖v i‖ := by
  have h := norm_sub_le (v (i-1)+v (i+1)) (degree L i • v i)
  rw [norm_smul,Real.norm_of_nonneg (degree_range L i).1] at h
  exact h.trans (add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_right (degree_range L i).2 (norm_nonneg _)))

noncomputable def forcing {T : ℝ} (L i : ℕ) (ν dν : ℝ) (v : ℕ→ClassicalProfile T) : Phase T :=
  delta L i (fun j => classicalVal (v j)) - (2*ν*dν) • (v i).ddq

theorem tangent_integral {T : ℝ} (hT : 0≤T) (L : ℕ) (p : ℝ) (hp : 0≤p)
    (ε ν dν : ℝ) (hν : 0<ν) (v w : ℕ→ClassicalProfile T)
    (h : TangentHalf L p ε ν dν v w) (i : ℕ) (hi : 1 ≤ i) (hL : i≤L) :
    (w i).ddq = (ν^2)⁻¹ • (ε • delta L i (fun j => classicalVal (w j)) +
      forcing L i ν dν v - pinLinear p hp (classicalVal (v i)) (classicalVal (w i))) ∧
    classicalVal (w i)=invCLM hT (w i).ddq ∧
    classicalDVal (w i)=primCLM hT (w i).ddq := by
  have ho := h.2 i hi hL
  refine ⟨?_,?_,physical_first_primitive hT _ ho.2.1⟩
  · ext x
    change (w i).ddq x = (ν^2)⁻¹ *
      (ε*((w (i-1)).q x.val+(w (i+1)).q x.val-degree L i*(w i).q x.val) +
        (((v (i-1)).q x.val+(v (i+1)).q x.val-degree L i*(v i).q x.val)-2*ν*dν*(v i).ddq x)
        -(p+1)*|(v i).q x.val|^p*(w i).q x.val)
    rw [←div_eq_inv_mul,eq_div_iff (pow_ne_zero 2 hν.ne')]
    linarith only [ho.2.2 x]
  · ext x
    exact ND_unique hT (w i).ddq (w i).q (w i).dq ho.1 ho.2.1 (w i).hd
      (fun t ht => by
        rw [show extend hT (w i).ddq t=(w i).ddq ⟨t,ht⟩ from extend_on_phase _ _ ⟨t,ht⟩]
        exact (w i).hdd ⟨t,ht⟩) x.val x.prop

theorem differentiated_forcing_bound {T : ℝ} {L i : ℕ} (hi : 1 ≤ i) (hL : i≤L)
    {ν dν ε M B : ℝ} (he : 0<ε) (he1 : ε≤1) (hM : 0≤M) (hB : |2*ν*dν|≤B)
    (v : ℕ→ClassicalProfile T)
    (hq : ∀ j≤L+1, ‖classicalVal (v j)‖≤M*ε^j)
    (hdd : ‖(v i).ddq‖≤M*ε^i) :
    ‖forcing L i ν dν v‖≤(4+B)*M*ε^(i-1) := by
  have hB0 : 0≤B := (abs_nonneg _).trans hB
  have hge (j : ℕ) (hj : i-1≤j) (hL' : j≤L+1) :
      ‖classicalVal (v j)‖≤M*ε^(i-1) :=
    (hq j hL').trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he1 hj) hM)
  -- The first summand uses the path degree bound, and the second is the frequency term.
  have hterm1 := (norm_delta L i (fun j => classicalVal (v j))).trans
    (add_le_add (add_le_add (hge (i-1) le_rfl (by omega)) (hge (i+1) (by omega) (by omega)))
      (mul_le_mul_of_nonneg_left (hge i (by omega) (by omega)) (by norm_num : (0:ℝ)≤2)))
  have hterm2 : |2*ν*dν| * ‖(v i).ddq‖≤B*(M*ε^(i-1)) := by
    apply mul_le_mul hB _ (norm_nonneg _) hB0
    exact hdd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he1 (by omega)) hM)
  have hf' : ‖forcing L i ν dν v‖≤‖delta L i (fun j => classicalVal (v j))‖+|2*ν*dν| * ‖(v i).ddq‖ := by
    unfold forcing
    rw [←Real.norm_eq_abs,←norm_smul]
    exact norm_sub_le _ _
  exact (hf'.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

theorem derivative_recurrence {T : ℝ} (hT : 0≤T) (L : ℕ) {p ε ν dν C A : ℝ}
    (hp : 0≤p) (he : 0<ε) (hν : 0<ν) (hC : 0<C)
    (hCb : T^2/(ν^2)≤C) (v w : ℕ→ClassicalProfile T)
    (h : TangentHalf L p ε ν dν v w)
    (hF : ∀ i : ℕ, 1 ≤ i → i≤L → ‖forcing L i ν dν v‖≤A*ε^(i-1))
    (hsmall : ∀ i : ℕ, 1 ≤ i → i≤L → C*(2*ε+(p+1)*‖classicalVal (v i)‖^p)≤1/2) :
    ∀ i : ℕ, 1 ≤ i → i≤L →
      ‖classicalVal (w i)‖ ≤ (2*C)*ε*(‖classicalVal (w (i-1))‖+‖classicalVal (w (i+1))‖)
        +(2*C*A)*ε^(i-1) := by
  intro i hi hL
  let U := classicalVal (v i)
  let X (j : ℕ) := classicalVal (w j)
  let Y := ε • delta L i X + forcing L i ν dν v - pinLinear p hp U (X i)
  obtain ⟨hdd,hval,_⟩ := tangent_integral hT L p hp ε ν dν hν v w h i hi hL
  have hN : ‖X i‖≤T^2*‖(w i).ddq‖ := by
    change ‖classicalVal (w i)‖≤_
    rw [hval]
    exact invNorm _ _
  rw [hdd,norm_smul,Real.norm_of_nonneg (by positivity : 0≤(ν^2)⁻¹)] at hN
  change ‖X i‖≤T^2*((ν^2)⁻¹*‖Y‖) at hN
  have hNV : ‖X i‖≤C*‖Y‖ := by
    refine hN.trans ?_
    rw [←mul_assoc,←div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hCb (norm_nonneg _)
  have hE := norm_sub_le (ε • delta L i X + forcing L i ν dν v) (pinLinear p hp U (X i))
  have hD := norm_add_le (ε • delta L i X) (forcing L i ν dν v)
  rw [norm_smul,Real.norm_of_nonneg he.le] at hD
  have h1 := (hD.trans
      (add_le_add (mul_le_mul_of_nonneg_left (norm_delta L i X) he.le) (hF i hi hL)))
  have h2 := hNV.trans (mul_le_mul_of_nonneg_left (hE.trans
    (add_le_add h1 (pinLinear_norm p hp U (X i)))) hC.le)
  have h3 := mul_le_mul_of_nonneg_right (hsmall i hi hL) (norm_nonneg (X i))
  change C*(2*ε+(p+1)*‖U‖^p)*‖X i‖ ≤ (1/2)*‖X i‖ at h3
  change ‖X i‖≤(2*C)*ε*(‖X (i-1)‖+‖X (i+1)‖)+(2*C*A)*ε^(i-1)
  nlinarith only [h2,h3]

theorem actual_tangent_order {T : ℝ} (hT : 0≤T) (L : ℕ) {p ε ν dν C A : ℝ}
    (hp : 0≤p) (he : 0<ε) (hν : 0<ν) (hC : 1≤C) (hA : 0≤A)
    (heSmall : 4*C*ε≤1/2) (hCb : T^2/(ν^2)≤C) (v w : ℕ→ClassicalProfile T)
    (h : TangentHalf L p ε ν dν v w)
    (hF : ∀ i : ℕ, 1 ≤ i → i≤L → ‖forcing L i ν dν v‖≤A*ε^(i-1))
    (hsmall : ∀ i : ℕ, 1 ≤ i → i≤L → C*(2*ε+(p+1)*‖classicalVal (v i)‖^p)≤1/2) :
    ∀ i : ℕ, i≤L →
      ‖classicalVal (w i)‖≤max (‖classicalVal (w 0)‖) (8*C*A)*(4*C)^(i-1)*ε^(i-1) := by
  have hC0 : 0<C := by linarith
  have h := weighted_max_path_inhom (c:=2*C) (ε:=ε) (A:=2*C*A)
    (by linarith) he (by linarith only [heSmall]) (by positivity)
    (fun j => ‖classicalVal (w j)‖) (fun _ => norm_nonneg _)
    (by dsimp only; rw [h.1,norm_zero])
    (derivative_recurrence hT L hp he hν hC0 hCb v w h hF hsmall)
  intro i hi
  have hh := h i hi
  rw [show 4*(2*C*A)=8*C*A by ring,show 2*(2*C)*ε=(4*C)*ε by ring,mul_pow] at hh
  simpa [mul_assoc] using hh

/-- Quantitative pointwise parameter tangent bound in the actual nonlinear half-chain,
with the underlying C²-amplitude envelope and IFT jet made explicit. -/
theorem physical_parameter_tangent_bound {T : ℝ} (hT : 0≤T) (L : ℕ) (k : ℝ)
    (hk : 1<k) (ε : ℝ) (he : 0<ε) (he1 : ε≤1) (ν : ℝ→ℝ) (dν C M B : ℝ)
    (hν : HasDerivAt ν dν ε) (hν0 : 0<ν ε)
    (hC : 1≤C) (hCb : T^2/(ν ε)^2≤C) (heS : 4*C*ε≤1/2)
    (hM : 0≤M) (hB : |2*ν ε*dν|≤B)
    (v : ℝ→ℕ→ClassicalProfile T) (w : ℕ→ClassicalProfile T)
    (hJet : ParamJetAt ε v w)
    (hPhysical : ∀ᶠ e in 𝓝 ε, PhysicalHalf L k e (ν e) (v e))
    (hq : ∀ j : ℕ, j ≤ L+1 → ‖classicalVal (v ε j)‖≤M*ε^j)
    (hdd : ∀ j : ℕ, 1≤j → j≤L → ‖(v ε j).ddq‖≤M*ε^j)
    (hsmall : ∀ i : ℕ, 1 ≤ i → i ≤ L →
       C*(2*ε+(2*k-2+1)*‖classicalVal (v ε i)‖ ^ (2*k-2)) ≤ 1/2) :
    ∀ i : ℕ, i ≤ L →
      ‖classicalVal (w i)‖ ≤ 
        max (‖classicalVal (w 0)‖) (8*C*((4+B)*M))*(4*C)^(i-1)*ε^(i-1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  exact actual_tangent_order hT L (by linarith : 0≤2*k-2) he hν0 hC (by positivity)
    heS hCb (v ε) w (actual_differentiated_half L k hk ε ν dν hν v w hJet hPhysical)
    (fun i hi hL => differentiated_forcing_bound hi hL he he1 hM hB (v ε) hq (hdd i hi hL))
    hsmall


private theorem fin_eventual_common {l : Filter ℝ} (n : ℕ) (P : ℕ → ℝ → ℝ → Prop)
    (hmono : ∀ i e a b, a ≤ b → P i e a → P i e b)
    (h : ∀ i  ≤  n, ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ e in l, P i e a) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ e in l, ∀ i  ≤  n, P i e a := by
  induction n with
  | zero =>
    obtain ⟨a,ha,he⟩ := h 0 le_rfl
    exact ⟨a,ha,he.mono fun e hp i hi => by simpa [Nat.eq_zero_of_le_zero hi] using hp⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih fun i hi => h i (by omega)
    obtain ⟨b,hb,hf⟩ := h (n+1) le_rfl
    refine ⟨max a b,ha.trans (le_max_left _ _),?_⟩
    filter_upwards [he,hf] with e he hf i hi
    by_cases hI : i ≤ n
    · exact hmono i e a (max a b) (le_max_left _ _) (he i hI)
    · have : i=n+1 := by omega
      subst i
      exact hmono (n+1) e b (max a b) (le_max_right _ _) hf

private theorem norm_of_scaled_limit {T : ℝ} (v : ℝ→Phase T) (i : ℕ) (z : Phase T)
    (hv : Tendsto (fun e => (e^i)⁻¹ • v e) (𝓝[>] (0:ℝ)) (𝓝 z)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ‖v e‖ ≤ M*e^i := by
  refine ⟨‖z‖+1,by positivity,?_⟩
  filter_upwards [norm_near_of_tendsto _ _ hv,
    (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, e∈Ioi 0)] with e hG he
  have heP : 0<e^i := pow_pos he i
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr heP.le),←div_eq_inv_mul] at hG
  exact (div_le_iff₀ heP).1 hG

private theorem tangent_C2_of_value_order {T : ℝ} (hT : 0 ≤ T) (L : ℕ)
    {p ε ν dν N C A : ℝ} (hp : 0 ≤ p) (he : 0<ε) (he1 : ε ≤ 1)
    (hν : 0<ν) (hN : 0 ≤ N) (_hA : 0 ≤ A) (hCb : (ν^2)⁻¹ ≤ C)
    (v w : ℕ→ClassicalProfile T) (h : TangentHalf L p ε ν dν v w)
    (hW : ∀ j : ℕ, j ≤ L → ‖classicalVal (w j)‖ ≤ N*ε^(j-1))
    (hF : ∀ i : ℕ, 1 ≤ i → i ≤ L → ‖forcing L i ν dν v‖ ≤ A*ε^(i-1))
    (hpin : ∀ i : ℕ, 1 ≤ i → i ≤ L → (p+1)*‖classicalVal (v i)‖^p ≤ 1) :
    ∀ i : ℕ, 1 ≤ i → i ≤ L →
      ‖classicalDVal (w i)‖ ≤ T*(C*(5*N+A))*ε^(i-1) ∧
      ‖(w i).ddq‖ ≤ C*(5*N+A)*ε^(i-1) := by
  intro i hi hiL
  obtain ⟨hEq,_,hPrim⟩ := tangent_integral hT L p hp ε ν dν hν v w h i hi hiL
  let g := fun j => classicalVal (w j)
  let X := ε • delta L i g + forcing L i ν dν v
  let Y := pinLinear p hp (classicalVal (v i)) (g i)
  have hn (j : ℕ) (hj : j ≤ L+1) (hj' : i ≤ (j-1)+2) :
      ε*‖g j‖ ≤ N*ε^(i-1) := by
    by_cases hJ : j ≤ L
    · have step := mul_le_mul_of_nonneg_left (hW j hJ) he.le
      calc
        ε*‖g j‖  ≤  N*ε^((j-1)+1) := by rw [pow_succ]; simpa [mul_left_comm,mul_comm,mul_assoc] using step
        _  ≤  N*ε^(i-1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one he.le he1 (by omega)) hN
    · have heq : j=L+1 := by omega
      subst j
      simp [g,h.1,mul_nonneg hN (pow_nonneg he.le _)]
  have hdel := mul_le_mul_of_nonneg_left (norm_delta L i g) he.le
  have hm := hn (i-1) (by omega) (by omega)
  have hj := hn (i+1) (by omega) (by omega)
  have hi' := hn i (by omega) (by omega)
  have hD : ‖ε • delta L i g‖ ≤ 4*(N*ε^(i-1)) := by
    rw [norm_smul,Real.norm_of_nonneg he.le]
    nlinarith only [hdel,hm,hj,hi']
  have hP : ‖Y‖ ≤ N*ε^(i-1) :=
    (pinLinear_norm p hp _ _).trans
      ((mul_le_mul_of_nonneg_right (hpin i hi hiL) (norm_nonneg _)).trans
          (by simpa [g] using hW i hiL))
  have hX : ‖X‖  ≤  4*(N*ε^(i-1))+A*ε^(i-1) :=
    (norm_add_le _ _).trans (add_le_add hD (hF i hi hiL))
  have hXY : ‖X-Y‖  ≤  (5*N+A)*ε^(i-1) :=
    ((norm_sub_le X Y).trans (add_le_add hX hP)).trans_eq (by ring)
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ (ν^2)⁻¹).trans hCb
  have hDD : ‖(w i).ddq‖ ≤ C*(5*N+A)*ε^(i-1) := by
    rw [hEq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (ν^2)⁻¹)]
    change (ν^2)⁻¹*‖X-Y‖ ≤ _
    refine (mul_le_mul hCb hXY (norm_nonneg _) hC0).trans_eq ?_
    ring
  refine ⟨?_,hDD⟩
  rw [hPrim]
  exact (primNorm hT _).trans ((mul_le_mul_of_nonneg_left hDD hT).trans_eq (by ring))

/-- The original chain parameter derivative has the printed distance-minus-one
order in the C² phase norm, using the local C¹ IFT chart and actual C² tails. -/
theorem physical_parameter_tangent_asymptotic {T : ℝ} (hT : 0<T) (L : ℕ)
    (k : ℝ) (hk : 1<k) (ν dν : ℝ→ℝ) (ν0 : ℝ) (hν0 : 0<ν0)
    (v w : ℝ→ℕ→ClassicalProfile T) (v0 : Phase T) (E : ℝ) (hE : 0<E)
    (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => classicalVal (v ε 0)) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ i : ℕ, 1   ≤   i → i  ≤  L →
       Tendsto (fun ε => classicalVal (v ε i)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ ε ∈ Ioo 0 E, PhysicalHalf L k ε (ν ε) (v ε))
    (hJet : ∀ ε ∈ Ioo 0 E, ParamJetAt ε v (w ε) ∧ HasDerivAt ν (dν ε) ε)
    (B D : ℝ) (hBd : ∀ᶠ ε in 𝓝[>] (0:ℝ), |2*ν ε*dν ε| ≤ B)
    (hD : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖classicalVal (w ε 0)‖ ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ i : ℕ, 1 ≤ i → i ≤ L →
       ‖classicalVal (w ε i)‖ + ‖classicalDVal (w ε i)‖ + ‖(w ε i).ddq‖ ≤ K*ε^(i-1) := by
  let l := 𝓝[>] (0:ℝ)
  let C := T^2/(ν0/2)^2+1
  let p := 2*k-2
  have hp : 0<p := by dsimp [p]; linarith
  have hC : 1 ≤ C := by dsimp [C]; exact le_add_of_nonneg_left (by positivity)
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hε : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hεPos : ∀ᶠ ε in l, 0<ε := self_mem_nhdsWithin
  have hεI : ∀ᶠ ε in l, ε∈Ioo 0 E :=
    hεPos.and (hε (Iio_mem_nhds hE))
  have hεO : ∀ᶠ ε in l, ε ≤ 1 := hε (Iic_mem_nhds zero_lt_one)
  have hνp : ∀ᶠ ε in l, ν0/2<ν ε := hν (lt_mem_nhds (by linarith))
  have hsE : ∀ᶠ ε in l, 4*C*ε ≤ 1/2 :=
    (hε.const_mul (4*C)) (show Iic (1/2 : ℝ) ∈ 𝓝 ((4*C)*0) from by rw [mul_zero]; exact Iic_mem_nhds (by norm_num))
  have hSmallPin (i : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L) :
      ∀ᶠ ε in l, C*(2*ε+(p+1)*‖classicalVal (v ε i)‖^p) ≤ 1/2 := by
    have hpow := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (hv i hi hiL).norm
    have hpow' : Tendsto (fun ε => ‖classicalVal (v ε i)‖^p) l (𝓝 0) :=
      by simpa [Real.zero_rpow hp.ne'] using hpow
    have hlim := ((hε.const_mul 2).add (hpow'.const_mul (p+1))).const_mul C
    have hlim' : Tendsto (fun ε => C*(2*ε+(p+1)*‖classicalVal (v ε i)‖^p)) l (𝓝 0) :=
      by simpa using hlim
    exact hlim' (Iic_mem_nhds (by norm_num))
  have hSmallAll : ∀ᶠ ε in l, ∀ i : ℕ, 1 ≤ i → i ≤ L →
      C*(2*ε+(p+1)*‖classicalVal (v ε i)‖^p) ≤ 1/2 := by
    apply (eventually_all_le (p:=fun i ε => 1 ≤ i → C*(2*ε+(p+1)*‖classicalVal (v ε i)‖^p) ≤ 1/2) L
      (fun i hL => ?_)).mono
    · exact fun _ he i hi hI => he i hI hi
    · by_cases hi : 1 ≤ i
      · exact (hSmallPin i hi hL).mono (fun _ h _ => h)
      · exact Eventually.of_forall fun _ h => (hi h).elim
  have hUnderlying := actual_physical_breather_C2 hT L k hk ν ν0 hν0 v v0 hv0pos hν hv0 hv
    (hεI.mono hODE)
  obtain ⟨Mq,hMq,hq⟩ := fin_eventual_common (l:=l) (L+1)
    (fun i e M => 0<e → ‖classicalVal (v e i)‖ ≤ M*e^i)
    (fun i e a b hab ha he => (ha he).trans
      (mul_le_mul_of_nonneg_right hab (pow_pos he i).le)) (by
    intro i hi
    by_cases h0 : i=0
    · subst i
      exact ⟨‖v0‖+1,by positivity,(norm_near_of_tendsto _ _ hv0).mono
        fun _ hb _ => by simpa using hb⟩
    · by_cases hL : i ≤ L
      · obtain ⟨M,hM,hg⟩ := norm_of_scaled_limit _ i _ (hUnderlying i (by omega) hL).1
        exact ⟨M,hM,hg.mono fun _ hb _ => hb⟩
      · have hi' : i=L+1 := by omega
        subst i
        refine ⟨0,le_rfl,hεI.mono ?_⟩
        intro e he _
        rw [(hODE e he).1,norm_zero,zero_mul])
  obtain ⟨Md,hMd,hd⟩ := fin_eventual_common (l:=l) L
    (fun i e M => 1 ≤ i → 0<e → ‖(v e i).ddq‖ ≤ M*e^i)
    (fun i e a b hab ha hi he => (ha hi he).trans
      (mul_le_mul_of_nonneg_right hab (pow_pos he i).le)) (by
    intro i hi
    by_cases h1 : 1 ≤ i
    · obtain ⟨M,hM,hg⟩ := norm_of_scaled_limit _ i _ (hUnderlying i h1 hi).2.2.1
      exact ⟨M,hM,hg.mono fun _ hb _ _ => hb⟩
    · exact ⟨0,le_rfl,Eventually.of_forall fun _ hi _ => (h1 hi).elim⟩)
  let M := max Mq Md
  let N := max D (8*C*((4+B)*M))*(4*C)^L
  let A := (4+B)*M
  let R := ((ν0/2)^2)⁻¹
  let K := N + T*(R*(5*N+A)) + R*(5*N+A)
  have hM : 0 ≤ M := hMq.trans (le_max_left _ _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBd.exists.choose_spec
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hεPos,hεI,hεO,hνp,hsE,hSmallAll,hq,hd,hBd,hD]
    with e he heI heO hνe heS hs hqe hde hbe hde0 i hi hiL
  have hνe0 : 0<ν e := by linarith
  have hCb : T^2/(ν e)^2 ≤ C :=
    (div_le_div_of_nonneg_left (sq_nonneg T) (by positivity)
      (pow_le_pow_left₀ (show 0 ≤ ν0/2 by positivity) hνe.le 2)).trans
        (by dsimp [C]; linarith)
  obtain ⟨hJetE,hνJet⟩ := hJet e heI
  have hNear := (show ∀ᶠ η in 𝓝 e, η∈Ioo 0 E from Ioo_mem_nhds heI.1 heI.2).mono hODE
  have hnq (j : ℕ) (hj : j ≤ L+1) : ‖classicalVal (v e j)‖ ≤ M*e^j := (hqe j hj he).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos he j).le)
  have hnd (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ L) : ‖(v e j).ddq‖ ≤ M*e^j := (hde j hj h1 he).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos he j).le)
  have hW (j : ℕ) (hj : j ≤ L) : ‖classicalVal (w e j)‖ ≤ N*e^(j-1) := by
    have hout := physical_parameter_tangent_bound hT.le L k hk e he heO ν (dν e) C M B
      hνJet hνe0 hC hCb heS hM hbe v (w e) hJetE hNear hnq hnd hs j hj
    exact hout.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (max_le_max_right _ hde0)
        (pow_le_pow_right₀ (by linarith : 1 ≤ 4*C) (by omega : j-1 ≤ L))
        (by positivity) (le_max_of_le_right (by positivity))) (pow_pos he _).le)
  have hRR : ((ν e)^2)⁻¹ ≤ R := by
    dsimp [R]
    simpa only [one_div] using (one_div_le_one_div_of_le
      (by positivity : 0<(ν0/2)^2)
      (pow_le_pow_left₀ (show 0≤ν0/2 by positivity) hνe.le 2))
  have hpin j (h1 : 1 ≤ j) (hj : j ≤ L) :
      (p+1)*‖classicalVal (v e j)‖^p ≤ 1 := by
    have hh := hs j h1 hj
    have hh0 : 0 ≤ (p+1)*‖classicalVal (v e j)‖^p := by positivity
    have h1C := mul_le_mul_of_nonneg_right hC
      (add_nonneg (by positivity : 0 ≤ 2*e) hh0)
    nlinarith only [hh,h1C,he]
  obtain ⟨hWd,hWdd⟩ := tangent_C2_of_value_order hT.le L hp.le he heO hνe0 hN hA hRR
    (v e) (w e) (actual_differentiated_half L k hk e ν (dν e) hνJet v (w e) hJetE hNear) hW
    (fun j h1 hj => differentiated_forcing_bound h1 hj he heO hM hbe (v e) hnq (hnd j h1 hj))
    hpin i hi hiL
  exact (add_le_add (add_le_add (hW i hiL) hWd) hWdd).trans_eq (by dsimp [K]; ring)

private theorem left_param_jet {T ε : ℝ} (c : ℕ)
    {v : ℝ→ℕ→ClassicalProfile T} {w : ℕ→ClassicalProfile T}
    (h : ParamJetAt ε v w) : ParamJetAt ε (fun e => leftHalf c (v e)) (leftHalf c w) := by
  constructor <;> intro i x <;> by_cases hi : i ≤ c
  · simpa [leftHalf,hi] using h.q (c-i) x
  · simp only [leftHalf,if_neg hi,ClassicalProfile.zero]
    exact hasDerivAt_const _ _
  · simpa [leftHalf,hi] using h.dq (c-i) x
  · simp only [leftHalf,if_neg hi,ClassicalProfile.zero]
    exact hasDerivAt_const _ _
  · simpa [leftHalf,hi] using h.ddq (c-i) x
  · simp only [leftHalf,if_neg hi,ClassicalProfile.zero,ContinuousMap.zero_apply]
    exact hasDerivAt_const _ _

private theorem right_param_jet {T ε : ℝ} (N c : ℕ)
    {v : ℝ→ℕ→ClassicalProfile T} {w : ℕ→ClassicalProfile T}
    (h : ParamJetAt ε v w) : ParamJetAt ε (fun e => rightHalf N c (v e)) (rightHalf N c w) := by
  constructor <;> intro i x <;> by_cases hi : c+i ≤ N
  · simpa [rightHalf,hi] using h.q (c+i) x
  · simp only [rightHalf,if_neg hi,ClassicalProfile.zero]
    exact hasDerivAt_const _ _
  · simpa [rightHalf,hi] using h.dq (c+i) x
  · simp only [rightHalf,if_neg hi,ClassicalProfile.zero]
    exact hasDerivAt_const _ _
  · simpa [rightHalf,hi] using h.ddq (c+i) x
  · simp only [rightHalf,if_neg hi,ClassicalProfile.zero,ContinuousMap.zero_apply]
    exact hasDerivAt_const _ _

/-- Part III, equation (5): the full finite physical path has the off-centre
distance-minus-one parameter derivative rate in the C² phase norm. -/
theorem actual_all_finite_chain_breather_tangent_C2 {T : ℝ} (hT : 0<T)
    {N c : ℕ} (hc : c ≤ N) (k : ℝ) (hk : 1<k) (ν dν : ℝ→ℝ)
    (ν0 : ℝ) (hν0 : 0<ν0) (v w : ℝ→ℕ→ClassicalProfile T)
    (v0 : Phase T) (E : ℝ) (hE : 0<E)
    (hv0pos : ∀ x : Icc 0 T, x.val∈Ioo 0 T → 0<v0 x)
    (hν : Tendsto ν (𝓝[>] (0:ℝ)) (𝓝 ν0))
    (hv0 : Tendsto (fun ε => classicalVal (v ε c)) (𝓝[>] (0:ℝ)) (𝓝 v0))
    (hv : ∀ j : ℕ, j ≤ N → j≠c →
       Tendsto (fun ε => classicalVal (v ε j)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hODE : ∀ ε ∈ Ioo 0 E, PhysicalPath N c k ε (ν ε) (v ε))
    (hJet : ∀ ε ∈ Ioo 0 E, ParamJetAt ε v (w ε) ∧ HasDerivAt ν (dν ε) ε)
    (B D : ℝ) (hBd : ∀ᶠ ε in 𝓝[>] (0:ℝ), |2*ν ε*dν ε| ≤ B)
    (hD : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖classicalVal (w ε c)‖ ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ j : ℕ, j ≤ N → j≠c →
       ‖classicalVal (w ε j)‖ + ‖classicalDVal (w ε j)‖ + ‖(w ε j).ddq‖ ≤
        K*ε^((if j<c then c-j else j-c)-1) := by
  have hleft0 : Tendsto (fun e => classicalVal (leftHalf c (v e) 0))
      (𝓝[>] (0:ℝ)) (𝓝 v0) := by simpa [leftHalf] using hv0
  have hleftv (i : ℕ) (hi : 1 ≤ i) (hI : i ≤ c) :
      Tendsto (fun e => classicalVal (leftHalf c (v e) i)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [leftHalf,hI] using hv (c-i) (by omega) (by omega)
  obtain ⟨KL,hKL,hL⟩ := physical_parameter_tangent_asymptotic hT c k hk ν dν ν0 hν0
    (fun e => leftHalf c (v e)) (fun e => leftHalf c (w e)) v0 E hE hv0pos hν hleft0 hleftv
    (fun e he => full_path_left hc (v e) (hODE e he))
    (fun e he => ⟨left_param_jet c (hJet e he).1,(hJet e he).2⟩) B D hBd
    (by simpa [leftHalf] using hD)
  have hright0 : Tendsto (fun e => classicalVal (rightHalf N c (v e) 0))
      (𝓝[>] (0:ℝ)) (𝓝 v0) := by simpa [rightHalf,hc] using hv0
  have hrightv (i : ℕ) (hi : 1 ≤ i) (hI : i ≤ N-c) :
      Tendsto (fun e => classicalVal (rightHalf N c (v e) i)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hs : c+i ≤ N := by omega
    simpa [rightHalf,hs] using hv (c+i) hs (by omega)
  obtain ⟨KR,hKR,hR⟩ := physical_parameter_tangent_asymptotic hT (N-c) k hk ν dν ν0 hν0
    (fun e => rightHalf N c (v e)) (fun e => rightHalf N c (w e)) v0 E hE hv0pos hν hright0 hrightv
    (fun e he => full_path_right hc (v e) (hODE e he))
    (fun e he => ⟨right_param_jet N c (hJet e he).1,(hJet e he).2⟩) B D hBd
    (by simpa [rightHalf,hc] using hD)
  refine ⟨max KL KR,hKL.trans (le_max_left _ _),?_⟩
  filter_upwards [hL,hR,(self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, e∈Ioi 0)]
    with e hLE hRE he j hJ hj
  by_cases hside : j<c
  · have hD1 : 1 ≤ c-j := by omega
    have hDL : c-j ≤ c := by omega
    have hIX : c-(c-j)=j := by omega
    simpa [hside,leftHalf,hDL,hIX] using
      (hLE (c-j) hD1 hDL).trans
        (mul_le_mul_of_nonneg_right (le_max_left KL KR) (pow_nonneg he.le (c-j-1)))
  · have hD1 : 1 ≤ j-c := by omega
    have hDR : j-c ≤ N-c := by omega
    have hIX : c+(j-c)=j := by omega
    simpa [hside,rightHalf,hIX,hJ] using
      (hRE (j-c) hD1 hDR).trans
        (mul_le_mul_of_nonneg_right (le_max_right KL KR) (pow_nonneg he.le (j-c-1)))

end HairerBreatherParam
