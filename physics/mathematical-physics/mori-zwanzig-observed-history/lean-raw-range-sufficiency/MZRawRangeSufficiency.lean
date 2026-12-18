import MZRawDysonNecessity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UniformSpace.UniformConvergence
open Set Filter MeasureTheory Function
open scoped Topology
noncomputable section
namespace MZYosida
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def shift (A : E →ₗ.[ℂ] E) (l : ℝ) : A.domain →ₗ[ℂ] E :=
  (l : ℂ) • A.domain.subtype - A.toFun

def Dissipative (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ x : A.domain, (inner ℂ (x:E) (A x)).re ≤ 0

theorem shift_apply (A : E →ₗ.[ℂ] E) (l : ℝ) (x : A.domain) :
    shift A l x = l • (x:E) - A x := rfl

theorem shift_coercive (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (x : A.domain) : l * ‖(x:E)‖ ≤ ‖shift A l x‖ := by
  by_cases hx : (x:E) = 0
  · simpa only [hx,norm_zero,mul_zero] using norm_nonneg (shift A l x)
  have hp : 0 < ‖(x:E)‖ := norm_pos_iff.mpr hx
  have hc : l * ‖(x:E)‖ * ‖(x:E)‖ ≤ ‖shift A l x‖ * ‖(x:E)‖ := calc
    l * ‖(x:E)‖ * ‖(x:E)‖ ≤ (inner ℂ (x:E) (shift A l x)).re := by
      rw [shift_apply,inner_sub_right]
      change _ ≤ (inner ℂ (x:E) ((l:ℂ) • (x:E)) - _).re
      rw [inner_smul_right,Complex.sub_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero, show (inner ℂ (x:E) (x:E)).re = ‖(x:E)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
      nlinarith [hA x]
    _ ≤ ‖inner ℂ (x:E) (shift A l x)‖ := Complex.re_le_norm _
    _ ≤ ‖shift A l x‖ * ‖(x:E)‖ := (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  exact (mul_le_mul_iff_left₀ hp).mp hc

theorem shift_inj (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) : Injective (shift A l) := by
  intro x y h
  have hc := shift_coercive A hA (l := l) (x-y)
  rw [map_sub,h,sub_self,norm_zero] at hc
  have hh : ‖((x-y : A.domain):E)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hc hl) (norm_nonneg _)
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hh))

def invLin (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) : E ≃ₗ[ℂ] A.domain :=
  (LinearEquiv.ofBijective (shift A l) ⟨shift_inj A hA hl,hs⟩).symm

def res (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l : ℝ}
    (hl : 0 < l) (hs : Surjective (shift A l)) : E →L[ℂ] E :=
  (A.domain.subtype.comp (invLin A hA hl hs).toLinearMap).mkContinuous l⁻¹ (fun x => by
    have hc := shift_coercive A hA (l := l) (invLin A hA hl hs x)
    have hg : shift A l (invLin A hA hl hs x) = x :=
      (invLin A hA hl hs).symm_apply_apply x
    rw [hg] at hc
    change ‖((invLin A hA hl hs x : A.domain):E)‖ ≤ l⁻¹ * ‖x‖
    rw [← div_eq_inv_mul,le_div_iff₀ hl,mul_comm]
    exact hc)

theorem res_norm (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l : ℝ}
    (hl : 0 < l) (hs : Surjective (shift A l)) : ‖res A hA hl hs‖ ≤ l⁻¹ := by
  apply LinearMap.mkContinuous_norm_le
  exact inv_nonneg.mpr hl.le

theorem res_shift (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l : ℝ}
    (hl : 0 < l) (hs : Surjective (shift A l)) (x : A.domain) :
    res A hA hl hs (shift A l x) = (x : E) :=
  congrArg (fun z : A.domain => (z:E)) ((invLin A hA hl hs).apply_symm_apply x)

theorem res_graph (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l : ℝ}
    (hl : 0 < l) (hs : Surjective (shift A l)) (x : E) :
    (res A hA hl hs x, l • res A hA hl hs x - x) ∈ A.graph := by
  let u := invLin A hA hl hs x
  have he : shift A l u = x := (invLin A hA hl hs).symm_apply_apply x
  rw [shift_apply] at he
  change ((u:E),l • (u:E)-x) ∈ A.graph
  rw [← he,sub_sub_cancel]
  exact A.mem_graph u

theorem graph_closed_of_range (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) : A.IsClosed := by
  have he : (A.graph : Set (E × E)) =
      {p | p.1 = res A hA hl hs (l • p.1-p.2)} := by
    ext p
    constructor
    · intro hp
      obtain ⟨u,hu,hv⟩ := A.mem_graph_iff.mp hp
      change p.1 = res A hA hl hs (l • p.1-p.2)
      rw [← hu,← hv,← shift_apply,res_shift]
    · intro hp
      change p.1 = res A hA hl hs (l • p.1-p.2) at hp
      have h := res_graph A hA hl hs (l • p.1-p.2)
      rw [← hp,sub_sub_cancel] at h
      exact h
  change IsClosed (A.graph : Set (E × E))
  rw [he]
  exact isClosed_eq continuous_fst ((res A hA hl hs).continuous.comp
    ((continuous_fst.const_smul l).sub continuous_snd))

theorem dense_domain_of_range (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) :
    Dense (A.domain : Set E) := by
  have hbot : A.domainᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x,hxy⟩ := hs y
    have h0 := hy (x:E) x.2
    rw [← hxy,shift_apply,inner_sub_right] at h0
    change inner ℂ (x:E) ((l:ℂ) • (x:E)) - inner ℂ (x:E) (A x) = 0 at h0
    rw [inner_smul_right] at h0
    have hh := congrArg Complex.re h0
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.zero_re] at hh
    rw [show (inner ℂ (x:E) (x:E)).re = ‖(x:E)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hh
    have hx : ‖(x:E)‖ = 0 := by
      by_contra hne
      have hn := lt_of_le_of_ne (norm_nonneg (x:E)) (Ne.symm hne)
      have hp := mul_pos hl (sq_pos_of_pos hn)
      linarith [hA x]
    have he : x = 0 := Subtype.ext (norm_eq_zero.mp hx)
    rw [← hxy,he,map_zero]
    exact Submodule.zero_mem _
  have hcl : A.domain.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot,Submodule.bot_orthogonal_eq_top]
  intro x
  have hs₁ : x ∈ (A.domain.topologicalClosure : Set E) := by rw [hcl]; trivial
  exact hs₁
theorem shift_add_resolvent_range
    (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l m : ℝ}
    (hl : 0 < l) (hs : Surjective (shift A l)) (hml : |m-l| < l) :
    Surjective (shift A m) := by
  let R := res A hA hl hs
  let B : E →L[ℂ] E := (l-m) • R
  have hb : ‖B‖ < 1 := by
    change ‖(l-m) • R‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    calc
      |m-l| * ‖R‖ ≤ |m-l| * l⁻¹ :=
        mul_le_mul_of_nonneg_left (res_norm A hA hl hs) (abs_nonneg _)
      _ < 1 := by rw [← div_eq_mul_inv,div_lt_iff₀ hl,one_mul]; exact hml
  let V := Units.oneSub B hb
  intro x
  let w := (↑(V⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) x
  let y := invLin A hA hl hs w
  refine ⟨y,?_⟩
  have h₁ : shift A l y = w := (invLin A hA hl hs).symm_apply_apply w
  have hy : (y:E) = R w := rfl
  have h₂ : w-B w = x := by
    have h := congrArg (fun F : E →L[ℂ] E => F x) V.mul_inv
    change (V.val * (↑V⁻¹ : E →L[ℂ] E)) x = (1 : E →L[ℂ] E) x at h
    rw [ContinuousLinearMap.mul_apply,Units.val_oneSub] at h
    exact h
  calc
    shift A m y = shift A l y - B w := by
      rw [shift_apply,shift_apply]
      change m • (y:E) - A y = l • (y:E) - A y - (l-m) • R w
      rw [← hy,sub_smul]
      abel
    _ = x := by rw [h₁,h₂]

def levels (l : ℝ) (n : ℕ) : ℝ := l * (1+n/2)
theorem levels_pos {l : ℝ} (hl : 0 < l) (n : ℕ) : 0 < levels l n :=
  mul_pos hl (by positivity)
theorem levels_unbounded {l : ℝ} (hl : 0 < l) :
    Tendsto (levels l) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < l/2 by positivity))
  unfold levels
  nlinarith

theorem range_levels (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) (n : ℕ) :
    Surjective (shift A (levels l n)) := by
  induction n with
  | zero => simpa [levels] using hs
  | succ n ih =>
    apply shift_add_resolvent_range A hA (levels_pos hl n) ih
    have h : levels l (n+1)-levels l n = l/2 := by simp [levels]; ring
    rw [h,abs_of_pos (by positivity)]
    unfold levels
    nlinarith [show 0 ≤ l * (n:ℝ) by positivity]

theorem resolvent_two_identity
    (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m)
    (hsl : Surjective (shift A l)) (hsm : Surjective (shift A m)) (x : E) :
    res A hA hm hsm x = res A hA hl hsl x +
      (l-m) • res A hA hl hsl (res A hA hm hsm x) := by
  let y := invLin A hA hm hsm x
  have hy : (y : E) = res A hA hm hsm x := rfl
  have hm' : shift A m y = x := (invLin A hA hm hsm).symm_apply_apply x
  have he : shift A l y = x + (l-m) • (y:E) := by
    rw [← hm',shift_apply,shift_apply,sub_smul]
    abel
  have hh := res_shift A hA hl hsl y
  rw [he,map_add,show res A hA hl hsl ((l-m) • (y:E)) =
    (l-m) • res A hA hl hsl y.1 from ((res A hA hl hsl).restrictScalars ℝ).map_smul _ _] at hh
  rw [← hy]
  exact hh.symm

theorem resolvent_commute
    (A : E →ₗ.[ℂ] E) (hA : Dissipative A) {l m : ℝ}
    (hl : 0 < l) (hm : 0 < m)
    (hsl : Surjective (shift A l)) (hsm : Surjective (shift A m)) :
    Commute (res A hA hl hsl) (res A hA hm hsm) := by
  by_cases h : l = m
  · subst m
    exact Commute.refl _
  ext x
  change res A hA hl hsl (res A hA hm hsm x) = _
  have h₁ := resolvent_two_identity A hA hl hm hsl hsm x
  have h₂ := resolvent_two_identity A hA hm hl hsm hsl x
  have hsc : (l-m) • (res A hA hl hsl (res A hA hm hsm x)) =
      (l-m) • (res A hA hm hsm (res A hA hl hsl x)) := by
    -- The two identities give the same scaled difference.
    calc
      _ = res A hA hm hsm x - res A hA hl hsl x := by
        exact (eq_sub_of_add_eq' h₁.symm)
      _ = _ := by
        have hu : l-m = -(m-l) := by ring
        rw [hu,neg_smul]
        have hh := eq_sub_of_add_eq' h₂.symm
        have hh' := congrArg Neg.neg hh
        rw [neg_sub] at hh'
        exact hh'.symm
  have hh := congrArg (fun x : E => (l-m)⁻¹ • x) hsc
  simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr h),one_smul] using hh

section Approx
variable (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
variable {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l))
def rn (n : ℕ) : E →L[ℂ] E :=
  res A hA (levels_pos hl n) (range_levels A hA hl hs n)
def jn (n : ℕ) : E →L[ℂ] E :=
  (levels l n) • rn A hA hl hs n
def an (n : ℕ) : E →L[ℂ] E :=
  (levels l n) • (jn A hA hl hs n - 1)

theorem jn_norm (n : ℕ) : ‖jn A hA hl hs n‖ ≤ 1 := by
  unfold jn
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (levels_pos hl n)]
  exact (mul_le_mul_of_nonneg_left
    (res_norm A hA (levels_pos hl n) (range_levels A hA hl hs n))
      (levels_pos hl n).le).trans_eq (mul_inv_cancel₀ (levels_pos hl n).ne')

theorem jn_graph (n : ℕ) (x : E) :
    (jn A hA hl hs n x,an A hA hl hs n x) ∈ A.graph := by
  have h := res_graph A hA (levels_pos hl n) (range_levels A hA hl hs n) x
  exact (A.graph.restrictScalars ℝ).smul_mem (levels l n) h

theorem jn_minus_self (n : ℕ) (x : A.domain) :
    jn A hA hl hs n (x:E) - (x:E) = rn A hA hl hs n (A x) := by
  have h := res_shift A hA (levels_pos hl n) (range_levels A hA hl hs n) x
  rw [shift_apply,map_sub] at h
  have h₁ : rn A hA hl hs n ((levels l n) • (x:E)) = jn A hA hl hs n (x:E) :=
    ((rn A hA hl hs n).restrictScalars ℝ).map_smul _ _
  change rn A hA hl hs n ((levels l n) • (x:E)) - rn A hA hl hs n (A x) = _ at h
  rw [h₁] at h
  calc
    _ = ((x:E) + rn A hA hl hs n (A x)) - (x:E) := congrArg (· - (x:E)) (eq_add_of_sub_eq h)
    _ = _ := by abel

theorem an_on_domain (n : ℕ) (x : A.domain) :
    an A hA hl hs n (x:E) = jn A hA hl hs n (A x) := by
  change levels l n • (jn A hA hl hs n (x:E) - (x:E)) = _
  rw [jn_minus_self]
  rfl

theorem tendsto_jn_on_domain (x : A.domain) :
    Tendsto (fun n => jn A hA hl hs n (x:E)) atTop (𝓝 (x:E)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [jn_minus_self]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb (n : ℕ) : ‖rn A hA hl hs n (A x)‖ ≤ (levels l n)⁻¹ * ‖A x‖ :=
    ((rn A hA hl hs n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (res_norm A hA (levels_pos hl n) (range_levels A hA hl hs n)) (norm_nonneg _))
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  simpa only [zero_mul] using (tendsto_inv_atTop_zero.comp (levels_unbounded hl)).mul_const ‖A x‖

theorem tendsto_jn (x : E) : Tendsto (fun n => jn A hA hl hs n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u,hu,hxu⟩ := Metric.mem_closure_iff.mp (dense_domain_of_range A hA hl hs x) (ε/4) (by positivity)
  let v : A.domain := ⟨u,hu⟩
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (tendsto_jn_on_domain A hA hl hs v) (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hh := hN n hn
  change dist (jn A hA hl hs n u) u < ε/2 at hh
  have hOp : dist (jn A hA hl hs n x) (jn A hA hl hs n u) ≤ dist x u := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((jn A hA hl hs n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (jn_norm A hA hl hs n) (norm_nonneg _)).trans_eq (one_mul _))
  have ht := dist_triangle (jn A hA hl hs n x) (jn A hA hl hs n u) x
  have ht' := dist_triangle (jn A hA hl hs n u) u x
  have huv : dist u x = dist x u := dist_comm _ _
  rw [huv] at ht'
  linarith

theorem tendsto_an_domain (x : A.domain) :
    Tendsto (fun n => an A hA hl hs n (x:E)) atTop (𝓝 (A x)) := by
  simpa only [an_on_domain] using tendsto_jn A hA hl hs (A x)

theorem an_commute (m n : ℕ) : Commute (an A hA hl hs m) (an A hA hl hs n) := by
  have hh : Commute (rn A hA hl hs m) (rn A hA hl hs n) :=
    resolvent_commute A hA (levels_pos hl m) (levels_pos hl n)
      (range_levels A hA hl hs m) (range_levels A hA hl hs n)
  have hj : Commute (jn A hA hl hs m) (jn A hA hl hs n) :=
    (hh.smul_left _).smul_right _
  exact (((hj.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).smul_left _).smul_right _
end Approx
def flow (B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := NormedSpace.exp ℝ (t • B)

theorem flow_deriv (B : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (flow B) (flow B t * B) t :=
  hasDerivAt_exp_smul_const B t

theorem flow_deriv_eval (B : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => flow B s x) (flow B t (B x)) t := by
  exact (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (flow_deriv B t))

theorem flow_zero (B : E →L[ℂ] E) : flow B 0 = 1 := by
  simp [flow,NormedSpace.exp_zero]

theorem flow_add (B : E →L[ℂ] E) (s t : ℝ) : flow B (s+t) = flow B s * flow B t := by
  have hc : Commute (s • B) (t • B) := ((Commute.refl B).smul_left s).smul_right t
  simp only [flow,add_smul]
  exact NormedSpace.exp_add_of_commute hc

theorem flow_contract (B : E →L[ℂ] E)
    (hB : ∀ x, (inner ℂ x (B x)).re ≤ 0) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖flow B t x‖ ≤ ‖x‖ := by
  let G := B.toLinearMap.graph
  have hg : ∀ {a b : E}, (a,b) ∈ G → (inner ℂ a b).re ≤ (0:ℝ) * ‖a‖^2 := by
    intro a b h
    have hb : b = B a := (B.toLinearMap.mem_graph_iff _).mp h
    simpa [hb] using hB a
  have he := MZRaw.norm_energy (⊤ : Submodule ℂ E) G hg (fun s => flow B s x)
    (fun s _ => (flow_deriv_eval B x s).continuousAt.continuousWithinAt)
    (fun s _ => Submodule.mem_top)
    (fun s _ => ?_) ht
  · simpa [flow_zero] using he
  · let z := flow B s x
    refine ⟨B z, (B.toLinearMap.mem_graph_iff _).mpr rfl,?_⟩
    have hc : Commute (flow B s) B := ((Commute.refl B).smul_left s).exp_left ℝ
    have hh := congrArg (fun F : E →L[ℂ] E => F x) hc.eq
    simpa only [Submodule.starProjection_top,ContinuousLinearMap.one_apply] using
      (show HasDerivAt (fun t => flow B t x) (B z) s from
        (show flow B s (B x) = B z from hh) ▸ flow_deriv_eval B x s)

theorem jn_contract_eval (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) (n : ℕ) (x : E) :
    ‖jn A hA hl hs n x‖ ≤ ‖x‖ := by
  have h := (jn A hA hl hs n).le_opNorm x
  exact h.trans (((mul_le_mul_of_nonneg_right (jn_norm A hA hl hs n) (norm_nonneg x))).trans_eq (one_mul _))

theorem an_dissipative (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
    {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l)) (n : ℕ) (x : E) :
    (inner ℂ x (an A hA hl hs n x)).re ≤ 0 := by
  have h : (inner ℂ x (jn A hA hl hs n x)).re ≤ ‖x‖^2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (jn_contract_eval A hA hl hs n x) (norm_nonneg x)).trans_eq (by ring)))
  change (inner ℂ x ((levels l n : ℂ) • (jn A hA hl hs n x - x))).re ≤ 0
  rw [inner_smul_right,inner_sub_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.sub_re,
    show (inner ℂ x x).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  exact mul_nonpos_of_nonneg_of_nonpos (levels_pos hl n).le (sub_nonpos.mpr h)

theorem flow_difference (B C : E →L[ℂ] E) (hBC : Commute B C)
    (hB : ∀ x, (inner ℂ x (B x)).re ≤ 0) (hC : ∀ x, (inner ℂ x (C x)).re ≤ 0)
    (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow C t x - flow B t x‖ ≤ t * ‖(C-B) x‖ := by
  let f : ℝ → E := fun s => (flow B (t-s) * flow C s) x
  let g : ℝ → E := fun s => (flow B (t-s) * flow C s) ((C-B) x)
  have hfg (s : ℝ) : HasDerivAt f (g s) s := by
    have hh : HasDerivAt (fun r : ℝ => t-r) (-1) s := (hasDerivAt_id s).const_sub t
    have hf := (flow_deriv B (t-s)).scomp s hh
    have hd := hf.mul (flow_deriv C s)
    have he : HasDerivAt (fun s => flow B (t-s) * flow C s)
        (flow B (t-s) * flow C s * (C-B)) s := by
      convert hd using 1
      simp only [Function.comp_apply,neg_one_smul,neg_mul,mul_sub, mul_assoc]
      have hComm : B * flow C s = flow C s * B := (hBC.smul_right s).exp_right ℝ |>.eq
      rw [hComm]
      abel
    exact ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s he
  have hbound s (hs : s ∈ Ico 0 t) : ‖g s‖ ≤ ‖(C-B) x‖ :=
    (flow_contract B hB (sub_nonneg.mpr hs.2.le) _).trans (flow_contract C hC hs.1 _)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (hfg s).hasDerivWithinAt) hbound t ⟨ht,le_rfl⟩
  simpa only [f,sub_self,sub_zero,flow_zero,one_mul,mul_one,mul_comm] using he
section Limit
variable (A : E →ₗ.[ℂ] E) (hA : Dissipative A)
variable {l : ℝ} (hl : 0 < l) (hs : Surjective (shift A l))
def sn (n : ℕ) (t : ℝ) : E →L[ℂ] E := flow (an A hA hl hs n) t

theorem sn_contract (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖sn A hA hl hs n t x‖ ≤ ‖x‖ :=
  flow_contract _ (an_dissipative A hA hl hs n) ht x

theorem sn_dist_contract (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    dist (sn A hA hl hs n t x) (sn A hA hl hs n t y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact sn_contract A hA hl hs n ht (x-y)

theorem sn_uniform_cauchy_domain (x : A.domain) {T : ℝ} (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun n t => sn A hA hl hs n t (x:E)) atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_an_domain A hA hl hs x).cauchySeq)
    (ε/(T+1)) (div_pos hε (by linarith))
  refine ⟨N,fun m hm n hn t ht => ?_⟩
  rw [dist_eq_norm]
  have hd := (hN m hm n hn)
  rw [dist_eq_norm] at hd
  have hc := flow_difference (an A hA hl hs n) (an A hA hl hs m)
    (an_commute A hA hl hs n m) (an_dissipative A hA hl hs n)
    (an_dissipative A hA hl hs m) (x:E) ht.1
  have h' : ‖sn A hA hl hs m t (x:E) - sn A hA hl hs n t (x:E)‖ ≤
      t * ‖an A hA hl hs m (x:E) - an A hA hl hs n (x:E)‖ := hc
  refine h'.trans_lt ?_
  have hq : T+1 > 0 := by linarith
  have hp := (lt_div_iff₀ hq).mp hd
  have hmul := mul_le_mul_of_nonneg_right (show t ≤ T+1 by linarith [ht.2])
    (norm_nonneg (an A hA hl hs m (x:E) - an A hA hl hs n (x:E)))
  nlinarith

theorem sn_uniform_cauchy (x : E) {T : ℝ} (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun n t => sn A hA hl hs n t x) atTop (Icc 0 T) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨u,hu,hxu⟩ := Metric.mem_closure_iff.mp (dense_domain_of_range A hA hl hs x) (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (sn_uniform_cauchy_domain A hA hl hs ⟨u,hu⟩ hT) (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn t ht => ?_⟩
  let f := fun j => sn A hA hl hs j t
  have h₁ := dist_triangle4 (f m x) (f m u) (f n u) (f n x)
  have h₂ := sn_dist_contract A hA hl hs m ht.1 x u
  have h₃ := sn_dist_contract A hA hl hs n ht.1 u x
  have h₄ := hN m hm n hn t ht
  change dist (f m x) (f m u) ≤ _ at h₂
  change dist (f n u) (f n x) ≤ _ at h₃
  change dist (f m u) (f n u) < _ at h₄
  rw [dist_comm u x] at h₃
  change dist (f m x) (f n x) < _
  linarith

theorem sn_cauchy (x : E) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun n => sn A hA hl hs n t x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (sn_uniform_cauchy A hA hl hs x ht) ε hε
  exact ⟨N,fun m hm n hn => hN m hm n hn t ⟨ht,le_rfl⟩⟩

def limfn (t : ℝ) (x : E) : E :=
  if ht : 0 ≤ t then (cauchySeq_tendsto_of_complete (sn_cauchy A hA hl hs x ht)).choose else x

theorem sn_tendsto (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => sn A hA hl hs n t x) atTop (𝓝 (limfn A hA hl hs t x)) := by
  rw [limfn,dif_pos ht]
  exact (cauchySeq_tendsto_of_complete (sn_cauchy A hA hl hs x ht)).choose_spec

def limitS (t : ℝ) : E →L[ℂ] E := by
  classical
  by_cases ht : 0 ≤ t
  · let F : E →ₗ[ℂ] E :=
      { toFun := limfn A hA hl hs t
        map_add' := fun x y => tendsto_nhds_unique (sn_tendsto A hA hl hs (x+y) ht)
          (by
            simpa only [map_add] using ((sn_tendsto A hA hl hs x ht).add (sn_tendsto A hA hl hs y ht)))
        map_smul' := fun c x => tendsto_nhds_unique (sn_tendsto A hA hl hs (c • x) ht)
          (by simpa only [map_smul,RingHom.id_apply] using (sn_tendsto A hA hl hs x ht).const_smul c) }
    refine F.mkContinuous 1 fun x => ?_
    change ‖limfn A hA hl hs t x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    exact le_of_tendsto (sn_tendsto A hA hl hs x ht).norm
      (Eventually.of_forall fun n => sn_contract A hA hl hs n ht x)
  · exact 1

theorem limitS_tendsto (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => sn A hA hl hs n t x) atTop (𝓝 (limitS A hA hl hs t x)) := by
  simp only [limitS,dif_pos ht]
  exact sn_tendsto A hA hl hs x ht

theorem limitS_contract (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖limitS A hA hl hs t x‖ ≤ ‖x‖ :=
  le_of_tendsto (limitS_tendsto A hA hl hs x ht).norm
    (Eventually.of_forall fun n => sn_contract A hA hl hs n ht x)

theorem limitS_unif (x : E) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun n t => sn A hA hl hs n t x)
      (fun t => limitS A hA hl hs t x) atTop (Icc 0 T) :=
  (sn_uniform_cauchy A hA hl hs x hT).tendstoUniformlyOn_of_tendsto
    (fun _ ht => limitS_tendsto A hA hl hs x ht.1)

theorem limitS_cont (x : E) : ContinuousOn (fun t => limitS A hA hl hs t x) (Ici 0) := by
  intro t ht
  have h0 : 0 ≤ t := ht
  have hu := (limitS_unif A hA hl hs x (T := t+1) (by linarith [h0])).continuousOn
    (Eventually.of_forall fun n s _ =>
      (flow_deriv_eval (an A hA hl hs n) x s).continuousAt.continuousWithinAt)
  have htc : t ∈ Icc (0:ℝ) (t+1) := ⟨h0,by linarith⟩
  exact (hu t htc).mono_of_mem_nhdsWithin
    (by
      have hnear : Iio (t+1) ∈ 𝓝 t := Iio_mem_nhds (by linarith)
      filter_upwards [nhdsWithin_le_nhds hnear,self_mem_nhdsWithin (s := Ici (0:ℝ))] with a ha hb
      exact ⟨hb,ha.le⟩)
theorem limitS_zero (x : E) : limitS A hA hl hs 0 x = x := by
  apply tendsto_nhds_unique (limitS_tendsto A hA hl hs x le_rfl)
  simpa [sn,flow_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

theorem limitS_semigroup {t s : ℝ} (ht : 0 ≤ t) (hs₀ : 0 ≤ s) (x : E) :
    limitS A hA hl hs t (limitS A hA hl hs s x) = limitS A hA hl hs (t+s) x := by
  have hpoint := limitS_tendsto A hA hl hs x hs₀
  have hstable := limitS_tendsto A hA hl hs (limitS A hA hl hs s x) ht
  have hprod : Tendsto (fun n => sn A hA hl hs n t (sn A hA hl hs n s x))
      atTop (𝓝 (limitS A hA hl hs t (limitS A hA hl hs s x))) := by
    rw [Metric.tendsto_atTop] at hstable hpoint ⊢
    intro ε hε
    obtain ⟨N,hN⟩ := hpoint (ε/2) (by positivity)
    obtain ⟨M,hM⟩ := hstable (ε/2) (by positivity)
    refine ⟨max N M,fun n hn => ?_⟩
    have hh := dist_triangle (sn A hA hl hs n t (sn A hA hl hs n s x))
      (sn A hA hl hs n t (limitS A hA hl hs s x))
      (limitS A hA hl hs t (limitS A hA hl hs s x))
    have hc := sn_dist_contract A hA hl hs n ht (sn A hA hl hs n s x) (limitS A hA hl hs s x)
    have h₁ := hN n ((le_max_left N M).trans hn)
    have h₂ := hM n ((le_max_right N M).trans hn)
    linarith
  have he n : sn A hA hl hs n t (sn A hA hl hs n s x) = sn A hA hl hs n (t+s) x := by
    change (flow (an A hA hl hs n) t * flow (an A hA hl hs n) s) x = _
    rw [← flow_add]
    rfl
  simp_rw [he] at hprod
  exact tendsto_nhds_unique hprod (limitS_tendsto A hA hl hs x (add_nonneg ht hs₀))

theorem limitS_commute_res {t : ℝ} (ht : 0 ≤ t) (x : E) :
    limitS A hA hl hs t (res A hA hl hs x) = res A hA hl hs (limitS A hA hl hs t x) := by
  have hc n : Commute (res A hA hl hs) (rn A hA hl hs n) :=
    resolvent_commute A hA hl (levels_pos hl n) hs (range_levels A hA hl hs n)
  have hc' n : Commute (res A hA hl hs) (sn A hA hl hs n t) := by
    have hj : Commute (res A hA hl hs) (jn A hA hl hs n) := (hc n).smul_right _
    have hA' : Commute (res A hA hl hs) (an A hA hl hs n) :=
      (hj.sub_right (Commute.one_right _)).smul_right _
    exact (hA'.smul_right t).exp_right ℝ
  have h₁ := limitS_tendsto A hA hl hs (res A hA hl hs x) ht
  have h₂ := (res A hA hl hs).continuous.continuousAt.tendsto.comp
    (limitS_tendsto A hA hl hs x ht)
  have he n : sn A hA hl hs n t (res A hA hl hs x) = res A hA hl hs (sn A hA hl hs n t x) :=
    congrArg (fun B : E →L[ℂ] E => B x) (hc' n).eq.symm
  simp_rw [he] at h₁
  exact tendsto_nhds_unique h₁ h₂

theorem uniform_interval_integral {f : ℕ → ℝ → E} {g : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (h : TendstoUniformlyOn f g atTop (Icc 0 t))
    (hf : ∀ n, IntervalIntegrable (f n) volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, f n s) atTop (𝓝 (∫ s in (0:ℝ)..t, g s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htp : 0 < t+1 := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp h)
    (ε/(t+1)) (div_pos hε htp))
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hf n) hg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => f n s - g s) (C := ε/(t+1)) (by
      intro s hs
      rw [uIoc_of_le ht] at hs
      have he := hN n hn s ⟨hs.1.le,hs.2⟩
      rw [dist_comm,dist_eq_norm] at he
      exact he.le)
  rw [sub_zero,abs_of_nonneg ht] at hb
  refine hb.trans_lt ?_
  apply (mul_lt_mul_iff_left₀ htp).mp
  rw [show ε/(t+1)*t*(t+1) = ε*t by field_simp]
  nlinarith

def primLimit (t : ℝ) (x : E) := ∫ s in (0:ℝ)..t, limitS A hA hl hs s x

theorem primLimit_tendsto (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, sn A hA hl hs n s x) atTop
      (𝓝 (primLimit A hA hl hs t x)) := by
  apply uniform_interval_integral ht (limitS_unif A hA hl hs x ht)
  · intro n
    exact (continuous_iff_continuousAt.mpr (fun s =>
      (flow_deriv_eval (an A hA hl hs n) x s).continuousAt)).intervalIntegrable _ _
  · exact ((limitS_cont A hA hl hs x).mono (fun _ hu => hu.1)).intervalIntegrable_of_Icc ht

theorem varying_contraction_limit {F : ℕ → E →L[ℂ] E} {u : ℕ → E} {x y : E}
    (hc : ∀ n v, ‖F n v‖ ≤ ‖v‖) (hu : Tendsto u atTop (𝓝 x))
    (hF : Tendsto (fun n => F n x) atTop (𝓝 y)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop] at hu hF ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hu (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := hF (ε/2) (by positivity)
  refine ⟨max N M,fun n hn => ?_⟩
  have h := dist_triangle (F n (u n)) (F n x) y
  have h₁ := hN n ((le_max_left N M).trans hn)
  have h₂ := hM n ((le_max_right N M).trans hn)
  have h₃ : dist (F n (u n)) (F n x) ≤ dist (u n) x := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hc n _
  linarith

theorem primLimit_original_graph (x : E) {t : ℝ} (ht : 0 ≤ t) :
    (primLimit A hA hl hs t x, limitS A hA hl hs t x-x) ∈ A.graph := by
  let v := fun n => ∫ s in (0:ℝ)..t, sn A hA hl hs n s x
  have hv : Tendsto v atTop (𝓝 (primLimit A hA hl hs t x)) :=
    primLimit_tendsto A hA hl hs x ht
  have hy : Tendsto (fun n => jn A hA hl hs n (v n)) atTop
      (𝓝 (primLimit A hA hl hs t x)) :=
    varying_contraction_limit (jn_contract_eval A hA hl hs) hv
      (tendsto_jn A hA hl hs (primLimit A hA hl hs t x))
  have hz (n : ℕ) : an A hA hl hs n (v n) = sn A hA hl hs n t x - x := by
    let B := an A hA hl hs n
    have hd s : HasDerivAt (fun s => sn A hA hl hs n s x) (B (sn A hA hl hs n s x)) s := by
      have hc : Commute (flow B s) B := ((Commute.refl B).smul_left s).exp_left ℝ
      have h := congrArg (fun F : E →L[ℂ] E => F x) hc.eq
      exact (show flow B s (B x) = B (flow B s x) from h) ▸ flow_deriv_eval B x s
    have hc : Continuous (fun s => sn A hA hl hs n s x) :=
      continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
      (fun s _ => hd s) ((B.continuous.comp hc).intervalIntegrable _ _)
    rw [B.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)] at hh
    simpa [B,v,sn,flow_zero] using hh
  have h₂ : Tendsto (fun n => an A hA hl hs n (v n)) atTop (𝓝 (limitS A hA hl hs t x-x)) := by
    simp_rw [hz]
    exact (limitS_tendsto A hA hl hs x ht).sub_const x
  exact (show IsClosed (A.graph : Set (E × E)) from graph_closed_of_range A hA hl hs).mem_of_tendsto
    (hy.prodMk_nhds h₂) (Eventually.of_forall (fun n => jn_graph A hA hl hs n (v n)))

def clampedOrbit (x : E) (t : ℝ) := limitS A hA hl hs (max t 0) x

theorem clampedOrbit_cont (x : E) : Continuous (clampedOrbit A hA hl hs x) :=
  (limitS_cont A hA hl hs x).comp_continuous (continuous_id.max continuous_const)
    (fun t => show 0 ≤ max t 0 from le_max_right _ _)

theorem clampedOrbit_agree (x : E) {t : ℝ} (ht : 0 ≤ t) :
    clampedOrbit A hA hl hs x t = limitS A hA hl hs t x := by
  simp [clampedOrbit,max_eq_left ht]

theorem clampedPrim_agree (x : E) {t : ℝ} (ht : 0 ≤ t) :
    MZRaw.prim (clampedOrbit A hA hl hs x) t = primLimit A hA hl hs t x := by
  apply intervalIntegral.integral_congr
  intro s hsi
  rw [uIcc_of_le ht] at hsi
  exact clampedOrbit_agree A hA hl hs x hsi.1

theorem classical_integrated_original (x : A.domain) {t : ℝ} (ht : 0 ≤ t) :
    limitS A hA hl hs t (x:E) - (x:E) = primLimit A hA hl hs t (A x) := by
  let R := res A hA hl hs
  let b := shift A l x
  have hr : R b = (x:E) := res_shift A hA hl hs x
  have hp : primLimit A hA hl hs t (x:E) = R (primLimit A hA hl hs t b) := by
    rw [← hr]
    unfold primLimit
    have hi : IntervalIntegrable (fun s => limitS A hA hl hs s b) volume 0 t :=
      ((limitS_cont A hA hl hs b).mono (fun z hz => hz.1)).intervalIntegrable_of_Icc ht
    rw [← R.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    intro s hsi
    rw [uIcc_of_le ht] at hsi
    exact limitS_commute_res A hA hl hs hsi.1 b
  have h₁ := primLimit_original_graph A hA hl hs (x:E) ht
  have h₂ := res_graph A hA hl hs (primLimit A hA hl hs t b)
  rw [← hp] at h₂
  have h := MZRawDyson.graph_is_functional A h₁ h₂
  rw [h]
  have hb : b = l • (x:E) - A x := shift_apply A l x
  have hInt (z : E) : IntervalIntegrable (fun s => limitS A hA hl hs s z) volume 0 t :=
    ((limitS_cont A hA hl hs z).mono (fun s hs => hs.1)).intervalIntegrable_of_Icc ht
  have hbb : primLimit A hA hl hs t b =
      l • primLimit A hA hl hs t (x:E) - primLimit A hA hl hs t (A x) := by
    rw [hb]
    unfold primLimit
    simp_rw [map_sub,show ∀ s : ℝ, limitS A hA hl hs s (l • (x:E)) =
      l • limitS A hA hl hs s (x:E) from fun s =>
        ((limitS A hA hl hs s).restrictScalars ℝ).map_smul _ _]
    have hi : IntervalIntegrable (fun s => l • limitS A hA hl hs s (x:E)) volume 0 t :=
      (((limitS_cont A hA hl hs (x:E)).const_smul l).mono
        (show Icc (0:ℝ) t ⊆ Ici 0 from fun _ h => h.1)).intervalIntegrable_of_Icc ht
    rw [intervalIntegral.integral_sub hi (hInt (A x)),
      intervalIntegral.integral_smul]
  rw [hbb,sub_sub_cancel]

theorem limitS_generator : MZRawDyson.GeneratedBy A (limitS A hA hl hs) := by
  intro x y
  constructor
  · intro hg
    obtain ⟨u,hu,huy⟩ := A.mem_graph_iff.mp hg
    change (u:E) = x at hu
    change A u = y at huy
    let w := clampedOrbit A hA hl hs y
    have hw : Continuous w := clampedOrbit_cont A hA hl hs y
    have h₀ : w 0 = y :=
      (clampedOrbit_agree A hA hl hs y le_rfl).trans (limitS_zero A hA hl hs y)
    have hder := (MZRaw.prim_der hw 0).const_add x
    rw [h₀] at hder
    apply hder.hasDerivWithinAt.congr
    · intro t ht
      have ha := classical_integrated_original A hA hl hs u (show 0 ≤ t from ht)
      rw [hu,huy,← clampedPrim_agree A hA hl hs y (show 0 ≤ t from ht)] at ha
      exact (eq_add_of_sub_eq ha).trans (add_comm _ _)
    · rw [limitS_zero,MZRaw.prim,intervalIntegral.integral_same,add_zero]
  · intro h
    have hSet : Ici (0:ℝ) \ {(0:ℝ)} = Ioi 0 := by ext z; simp [lt_iff_le_and_ne,ne_comm]
    have h₂ := hasDerivWithinAt_iff_tendsto_slope.mp h
    rw [hSet] at h₂
    have h₂' : Tendsto (fun t => t⁻¹ • (limitS A hA hl hs t x-x)) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      have he : slope (fun t => limitS A hA hl hs t x) (0:ℝ) =
          fun t => t⁻¹ • (limitS A hA hl hs t x-x) := by
        funext t
        rw [slope_def_module,sub_zero]
        change t⁻¹ • (limitS A hA hl hs t x - limitS A hA hl hs 0 x) = _
        rw [limitS_zero]
      exact he ▸ h₂
    let w := clampedOrbit A hA hl hs x
    have hw : Continuous w := clampedOrbit_cont A hA hl hs x
    have h₀ : w 0 = x :=
      (clampedOrbit_agree A hA hl hs x le_rfl).trans (limitS_zero A hA hl hs x)
    have h₁ := (MZRaw.prim_der hw 0).tendsto_slope_zero_right
    rw [h₀] at h₁
    have h₁' : Tendsto (fun t => t⁻¹ • primLimit A hA hl hs t x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      refine (show Tendsto (fun t => t⁻¹ • MZRaw.prim w t) _ _ from ?_).congr' ?_
      · simpa only [zero_add,MZRaw.prim,intervalIntegral.integral_same,sub_zero] using h₁
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
        rw [clampedPrim_agree A hA hl hs x (le_of_lt ht)]
    apply (show IsClosed (A.graph : Set (E × E)) from graph_closed_of_range A hA hl hs).mem_of_tendsto
      (h₁'.prodMk_nhds h₂')
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
    exact (A.graph.restrictScalars ℝ).smul_mem t⁻¹
      (primLimit_original_graph A hA hl hs x (le_of_lt ht))

include hA hl hs in
theorem yosida_actual_contractive_generation :
    ∃ S : ℝ → E →L[ℂ] E,
      MZRawDyson.SemigroupOnPositive S ∧ MZRawDyson.GeneratedBy A S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ ‖x‖) ∧
      ∀ t ≥ 0, ∀ x, ((∫ s in (0:ℝ)..t, S s x),S t x - x) ∈ A.graph := by
  refine ⟨limitS A hA hl hs,⟨limitS_cont A hA hl hs, limitS_zero A hA hl hs,?_⟩,
    limitS_generator A hA hl hs,fun t ht x => limitS_contract A hA hl hs x ht,
    fun t ht x => primLimit_original_graph A hA hl hs x ht⟩
  exact fun t ht s hs₀ x => limitS_semigroup A hA hl hs ht hs₀ x

end Limit
def shiftDown (A : E →ₗ.[ℂ] E) (w : ℝ) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun - (w : ℂ) • A.domain.subtype

theorem shiftDown_apply (A : E →ₗ.[ℂ] E) (w : ℝ) (x : A.domain) :
    shiftDown A w x = A x - w • (x:E) := rfl

theorem shiftDown_dissipative (A : E →ₗ.[ℂ] E) {w : ℝ}
    (ha : ∀ x : A.domain, (inner ℂ (x:E) (A x)).re ≤ w * ‖(x:E)‖^2) :
    Dissipative (shiftDown A w) := by
  intro x
  change (inner ℂ (x:E) (A x-(w:ℂ) • (x:E))).re ≤ 0
  rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      show (inner ℂ (x:E) (x:E)).re = ‖(x:E)‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  exact sub_nonpos.mpr (ha x)

def rescaledS (S : ℝ → E →L[ℂ] E) (w : ℝ) (t : ℝ) := Real.exp (w*t) • S t

theorem rescaledS_semigroup (S : ℝ → E →L[ℂ] E)
    (hS : MZRawDyson.SemigroupOnPositive S) (w : ℝ) :
    MZRawDyson.SemigroupOnPositive (rescaledS S w) := by
  refine ⟨fun x => (by fun_prop : Continuous (fun t : ℝ => Real.exp (w*t))).continuousOn.smul
    (hS.1 x),fun x => ?_,fun t ht s hs x => ?_⟩
  · change Real.exp (w * 0) • S 0 x = _
    rw [mul_zero,Real.exp_zero,one_smul,hS.2.1]
  · change Real.exp (w*t) • S t ((Real.exp (w*s)) • S s x) =
      (Real.exp (w*(t+s))) • S (t+s) x
    rw [show S t (Real.exp (w*s) • S s x) = Real.exp (w*s) • S t (S s x) from
      ((S t).restrictScalars ℝ).map_smul _ _,smul_smul,hS.2.2 _ ht _ hs,
      ← Real.exp_add,← mul_add]

theorem rescaledS_generator (A : E →ₗ.[ℂ] E) (w : ℝ) (S : ℝ → E →L[ℂ] E)
    (hS : MZRawDyson.SemigroupOnPositive S)
    (hgen : MZRawDyson.GeneratedBy (shiftDown A w) S) :
    MZRawDyson.GeneratedBy A (rescaledS S w) := by
  intro x y
  have h_exp (c : ℝ) : HasDerivWithinAt (fun t : ℝ => Real.exp (c*t)) c (Ici 0) 0 := by
    have hx := ((hasDerivAt_id (0:ℝ)).const_mul c).exp
    simpa using hx.hasDerivWithinAt (s := Ici (0:ℝ))
  constructor
  · intro ha
    obtain ⟨u,hu,hy⟩ := A.mem_graph_iff.mp ha
    change (u:E) = x at hu
    change A u = y at hy
    have hg : (x,y-w • x) ∈ (shiftDown A w).graph := by
      have h := (shiftDown A w).mem_graph u
      rwa [shiftDown_apply,hu,hy] at h
    have hv := (h_exp w).smul ((hgen _ _).mp hg)
    simp only [mul_zero,Real.exp_zero,one_smul,hS.2.1] at hv
    convert hv using 1
    abel
  · intro h
    have hv := (h_exp (-w)).smul h
    have he : HasDerivWithinAt (fun t => S t x) (y-w • x) (Ici 0) 0 := by
      have hs : (fun t : ℝ => Real.exp ((-w)*t) • rescaledS S w t x) = fun t => S t x := by
        funext t
        change Real.exp ((-w)*t) • (Real.exp (w*t) • S t x) = S t x
        rw [smul_smul, ← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]
      have h0 : rescaledS S w 0 x = x := (rescaledS_semigroup S hS w).2.1 x
      change HasDerivWithinAt (fun t => Real.exp ((-w)*t) • rescaledS S w t x)
        (Real.exp ((-w)*0) • y + (-w) • rescaledS S w 0 x) (Ici 0) 0 at hv
      rw [hs,mul_zero,Real.exp_zero,one_smul,h0,neg_smul] at hv
      convert hv using 1
      abel
    obtain ⟨u,hu,hy⟩ := (shiftDown A w).mem_graph_iff.mp ((hgen _ _).mpr he)
    change (u:E) = x at hu
    change A u - w • (u:E) = y-w • x at hy
    rw [hu] at hy
    have hh := congrArg (· + w • x) hy
    change A u - w • x + w • x = y - w • x + w • x at hh
    exact A.mem_graph_iff.mpr ⟨u,hu,by simpa only [sub_add_cancel] using hh⟩


theorem yosida_shifted_generation
    (A : E →ₗ.[ℂ] E) {w lam : ℝ} (hw : w < lam)
    (hd : ∀ x : A.domain, (inner ℂ (x:E) (A x)).re ≤ w * ‖(x:E)‖^2)
    (hs : Surjective (shift A lam)) :
    ∃ S : ℝ → E →L[ℂ] E,
      MZRawDyson.SemigroupOnPositive S ∧ MZRawDyson.GeneratedBy A S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ Real.exp (w*t) * ‖x‖) ∧
      ∀ t ≥ 0, ∀ x, ((∫ s in (0:ℝ)..t, S s x),S t x-x) ∈ A.graph := by
  have hs₀ : Surjective (shift (shiftDown A w) (lam-w)) := by
    intro v
    obtain ⟨x,hx⟩ := hs v
    refine ⟨x,?_⟩
    rw [← hx,shift_apply,shift_apply,shiftDown_apply,sub_smul]
    abel
  obtain ⟨S,hS,hgen,hb,-⟩ := yosida_actual_contractive_generation (shiftDown A w)
    (shiftDown_dissipative A hd) (sub_pos.mpr hw) hs₀
  let V := rescaledS S w
  have hV := rescaledS_semigroup S hS w
  have hG := rescaledS_generator A w S hS hgen
  refine ⟨V,hV,hG,?_ ,?_⟩
  · intro t ht x
    change ‖Real.exp (w*t) • S t x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb t ht x) (Real.exp_pos _).le
  · intro t ht x
    exact MZRawDyson.ambient_primitive_graph A V hV hG x ht

section Raw
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rawCompression (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) : K →ₗ.[ℂ] K where
  domain := L.domain.comap K.subtype
  toFun := (K.starProjection.codRestrict K (K.starProjection_apply_mem)).toLinearMap.comp <|
    L.toFun.comp ((K.subtype.comp (L.domain.comap K.subtype).subtype).codRestrict
      L.domain (fun u => u.2))

theorem raw_apply_coe {K : Submodule ℂ H} [K.HasOrthogonalProjection] {L : H →ₗ.[ℂ] H}
    (u : (rawCompression K L).domain) :
    (rawCompression K L u : H) = K.starProjection (L ⟨(u.1:H),u.2⟩) := rfl

theorem shifted_closed_dense
    (A : E →ₗ.[ℂ] E) {w lam : ℝ} (hw : w < lam)
    (hd : ∀ x : A.domain, (inner ℂ (x:E) (A x)).re ≤ w * ‖(x:E)‖^2)
    (hs : Surjective (shift A lam)) : A.IsClosed ∧ Dense (A.domain : Set E) := by
  have hs₀ : Surjective (shift (shiftDown A w) (lam-w)) := by
    intro v
    obtain ⟨x,hx⟩ := hs v
    refine ⟨x,?_⟩
    rw [← hx,shift_apply,shift_apply,shiftDown_apply,sub_smul]
    abel
  let hD := shiftDown_dissipative A hd
  have hc := graph_closed_of_range _ hD (sub_pos.mpr hw) hs₀
  have he : (A.graph : Set (E × E)) =
      (fun p : E × E => (p.1,p.2-w • p.1)) ⁻¹' ((shiftDown A w).graph : Set (E × E)) := by
    ext p
    rw [mem_preimage]
    constructor
    · intro hp
      obtain ⟨u,hu,hv⟩ := A.mem_graph_iff.mp hp
      change (u:E) = p.1 at hu
      change A u = p.2 at hv
      exact (shiftDown A w).mem_graph_iff.mpr ⟨u,hu,by rw [shiftDown_apply,hu,hv]⟩
    · intro hp
      obtain ⟨u,hu,hv⟩ := (shiftDown A w).mem_graph_iff.mp hp
      change (u:E) = p.1 at hu
      change shiftDown A w u = p.2-w • p.1 at hv
      rw [shiftDown_apply,hu] at hv
      exact A.mem_graph_iff.mpr ⟨u,hu,by
        have hh : A u - w • p.1 + w • p.1 = p.2 - w • p.1 + w • p.1 :=
          congrArg (fun z : E => z + w • p.1) hv
        simpa only [sub_add_cancel] using hh⟩
  constructor
  · change IsClosed (A.graph : Set (E × E))
    rw [he]
    exact hc.preimage (continuous_fst.prodMk
      (continuous_snd.sub (continuous_fst.const_smul w)))
  · exact dense_domain_of_range (shiftDown A w) hD (sub_pos.mpr hw) hs₀

/-- Actual sufficiency in (R.1) on all hidden data, by Yosida approximation
of the original compressed partial operator. No generator theorem is assumed. -/
theorem theorem1_raw_range_sufficiency
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : IsClosed (K : Set H))
    (L : H →ₗ.[ℂ] H) {w lam : ℝ} (hl : w < lam)
    (hd : ∀ x : L.domain, (inner ℂ (x:H) (L x)).re ≤ w * ‖(x:H)‖^2)
    (hR : ∀ z : K, ∃ a : L.domain, (a:H) ∈ K ∧ lam • (a:H) - K.starProjection (L a) = (z:H)) :
    (rawCompression K L).IsClosed ∧ Dense ((rawCompression K L).domain : Set K) ∧
    ∃ S : ℝ → K →L[ℂ] K, MZRawDyson.SemigroupOnPositive S ∧
      MZRawDyson.GeneratedBy (rawCompression K L) S ∧
      (∀ t ≥ 0, ∀ x, ‖S t x‖ ≤ Real.exp (w*t) * ‖x‖) ∧
      ∀ x : K, ∀ t ≥ 0, ∃ u : L.domain, (u:H) ∈ K ∧
        (u:H) = MZRaw.prim (fun s => (S s x : H)) t ∧
        (S t x : H) = (x:H) + K.starProjection (L u) := by
  letI : CompleteSpace K := hK.completeSpace_coe
  let A := rawCompression K L
  have hA : ∀ a : A.domain, (inner ℂ (a:K) (A a)).re ≤ w * ‖(a:K)‖^2 := by
    intro a
    let u : L.domain := ⟨(a.1:H),a.2⟩
    have hq : (A a : H) = K.starProjection (L u) := rfl
    have h : inner ℂ (u:H) (K.starProjection (L u)) = inner ℂ (u:H) (L u) := by
      have h₀ := K.starProjection_inner_eq_zero (L u) (u:H) a.1.2
      rw [inner_sub_left,sub_eq_zero] at h₀
      rw [← inner_conj_symm (u:H) (L u),
        ← inner_conj_symm (u:H) (K.starProjection (L u)),h₀]
    change (inner ℂ (u:H) (A a:H)).re ≤ w * ‖(u:H)‖^2
    rw [hq,h]
    exact hd u
  have hS : Surjective (shift A lam) := by
    intro z
    obtain ⟨a,ha,haz⟩ := hR z
    let u : A.domain := ⟨⟨a.1,ha⟩,a.2⟩
    refine ⟨u,Subtype.ext ?_⟩
    rw [shift_apply]
    exact haz
  obtain ⟨hc,hde⟩ := shifted_closed_dense A hl hA hS
  refine ⟨hc,hde,?_⟩
  obtain ⟨S,hsg,hgen,hb,hG⟩ := yosida_shifted_generation A hl hA hS
  refine ⟨S,hsg,hgen,hb,?_⟩
  intro x t ht
  obtain ⟨v,hv,hout⟩ := A.mem_graph_iff.mp (hG t ht x)
  change (v:K) = ∫ s in (0:ℝ)..t, S s x at hv
  change A v = S t x-x at hout
  let u : L.domain := ⟨(v.1:H),v.2⟩
  refine ⟨u,v.1.2,?_ ,?_⟩
  · change (K.subtypeL (v:K)) = _
    rw [hv,MZRaw.prim,← K.subtypeL.intervalIntegral_comp_comm
      (((hsg.1 x).mono (show Icc 0 t ⊆ Ici 0 from fun _ h => h.1)).intervalIntegrable_of_Icc ht)]
    rfl
  · have he := congrArg (fun z : K => (z:H)) hout
    change K.starProjection (L u) = (S t x:H)-(x:H) at he
    rw [he]
    abel
end Raw
end MZYosida