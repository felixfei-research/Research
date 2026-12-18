import ConeOperator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Fin
open Set
open scoped BigOperators
noncomputable section
namespace ConeEinstein

abbrev Pt (k : ℕ) := Option (Fin k) → ℝ

variable {k : ℕ}

def δI : Fin k → Fin k → ℝ := fun i j => if i = j then 1 else 0

def bump (p : Pt k) (a : Option (Fin k)) (s : ℝ) : Pt k :=
  fun b => p b + if a = b then s else 0

def r2 (p : Pt k) := ∑ i : Fin k, (p (some i))^2

def den (p : Pt k) := 1-r2 p

def f (t : ℝ) : ℝ := Real.sin (t/2)^2

def f1 (t : ℝ) : ℝ := Real.sin (t/2) * Real.cos (t/2)

def f2 (t : ℝ) : ℝ := (1-2*f t)/2

def B (p : Pt k) (i j : Fin k) := δI i j + p (some i)*p (some j)/den p

def BI (p : Pt k) (i j : Fin k) := δI i j - p (some i)*p (some j)

def g (p : Pt k) : Option (Fin k) → Option (Fin k) → ℝ
  | none, none => 1
  | some i, some j => f (p none) * B p i j
  | _, _ => 0

def gi (p : Pt k) : Option (Fin k) → Option (Fin k) → ℝ
  | none, none => 1
  | some i, some j => BI p i j / f (p none)
  | _, _ => 0

def pd (F : Pt k → ℝ) (p : Pt k) (a : Option (Fin k)) : ℝ :=
  deriv (fun s => F (bump p a s)) 0

theorem f_deriv (t : ℝ) : HasDerivAt f (f1 t) t := by
  have hd := ((Real.hasDerivAt_sin (t/2)).comp t ((hasDerivAt_id t).div_const 2)).pow 2
  convert hd using 1
  simp [f1]
  ring

theorem f1_deriv (t : ℝ) : HasDerivAt f1 (f2 t) t := by
  have hs := (Real.hasDerivAt_sin (t/2)).comp t ((hasDerivAt_id t).div_const 2)
  have hc := (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)
  convert hs.mul hc using 1
  simp [f1,f2,f]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

theorem f1_sq (t : ℝ) : f1 t ^ 2 = f t * (1-f t) := by
  unfold f1 f
  rw [mul_pow,show Real.cos (t/2)^2 = 1-Real.sin (t/2)^2 by
    linarith [Real.sin_sq_add_cos_sq (t/2)]]

theorem bump_at_zero (p : Pt k) (a : Option (Fin k)) : bump p a 0 = p := by
  funext b
  simp [bump,ite_self]

theorem coord_deriv (p : Pt k) (a b : Option (Fin k)) :
    HasDerivAt (fun s => bump p a s b) (if a = b then 1 else 0) 0 := by
  by_cases h : a = b
  · simpa [bump,h] using ((hasDerivAt_id (0:ℝ)).const_add (p b))
  · simpa [bump,h] using (hasDerivAt_const (0:ℝ) (p b))

theorem den_deriv (p : Pt k) (a : Option (Fin k)) :
    HasDerivAt (fun s => den (bump p a s))
      (- ∑ i : Fin k, 2*p (some i)*(if a = some i then 1 else 0)) 0 := by
  have h (i : Fin k) := (coord_deriv p a (some i)).pow 2
  have h' (i : Fin k) :
      HasDerivAt (fun s => (bump p a s (some i))^2)
        (2*p (some i)*(if a = some i then 1 else 0)) 0 := by
    convert h i using 1
    rw [bump_at_zero]
    ring
  simpa [den,r2] using (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h' i)).const_sub 1

theorem B_deriv (p : Pt k) (hp : den p ≠ 0) (a : Option (Fin k)) (i j : Fin k) :
    HasDerivAt (fun s => B (bump p a s) i j)
      ((((if a = some i then 1 else 0)*p (some j) + p (some i)*(if a = some j then 1 else 0))*den p
        + p (some i)*p (some j)*(∑ l : Fin k, 2*p (some l)*(if a = some l then 1 else 0))) / den p^2) 0 := by
  have hden : den (bump p a 0) ≠ 0 := by rwa [bump_at_zero]
  have he := (((coord_deriv p a (some i)).mul (coord_deriv p a (some j))).div (den_deriv p a) hden).const_add (δI i j)
  convert he using 1
  simp only [Pi.mul_apply,bump_at_zero]
  ring
theorem scalar_deriv (p : Pt k) (a : Option (Fin k)) :
    HasDerivAt (fun s => f (bump p a s none)) (f1 (p none)*(if a = none then 1 else 0)) 0 := by
  have h := (f_deriv (bump p a 0 none)).comp 0 (coord_deriv p a none)
  simpa only [Function.comp_def,bump_at_zero] using h

theorem sum_delta (i : Fin k) (v : Fin k → ℝ) : (∑ j, δI i j * v j) = v i := by
  classical
  simp [δI,ite_mul,eq_comm]

theorem B_symm (p : Pt k) (i j : Fin k) : B p i j = B p j i := by
  unfold B δI
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h,mul_comm]

theorem sum_yB (p : Pt k) (hD : den p ≠ 0) (i : Fin k) :
    (∑ j, p (some j)*B p j i) = p (some i)/den p := by
  calc
    _ = (∑ j, δI i j*p (some j)) + (∑ j, (p (some j))^2*(p (some i)/den p)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [B_symm p j i]
      unfold B
      ring
    _ = _ := by
      rw [sum_delta,← Finset.sum_mul]
      change p (some i) + r2 p*(p (some i)/den p) = _
      field_simp
      unfold den
      ring

theorem pd_g_none (p : Pt k) (hD : den p ≠ 0) (i j : Fin k) :
    pd (fun x => g x (some i) (some j)) p none = f1 (p none)*B p i j := by
  have h := ((scalar_deriv p none).mul (B_deriv p hD none i j)).deriv
  simpa [pd,g,bump_at_zero] using h

theorem pd_g_some (p : Pt k) (hD : den p ≠ 0) (c i j : Fin k) :
    pd (fun x => g x (some i) (some j)) p (some c) =
      f (p none) * (((δI c i*p (some j)+p (some i)*δI c j)*den p+
        2*p (some i)*p (some j)*p (some c))/den p^2) := by
  have hh : (∑ l : Fin k, 2*p (some l)*(if (some c : Option (Fin k)) = some l then 1 else 0)) =
      2*p (some c) := by
    classical
    simp [mul_ite,eq_comm]
  have h := ((scalar_deriv p (some c)).mul (B_deriv p hD (some c) i j)).deriv
  rw [hh] at h
  simp only [g,pd,bump_at_zero,Option.some.injEq,reduceCtorEq,ite_false,mul_zero,zero_add] at h ⊢
  convert h using 1
  unfold δI
  ring

def α (t : ℝ) : ℝ := f1 t/(2*f t)

def Γ (p : Pt k) : Option (Fin k) → Option (Fin k) → Option (Fin k) → ℝ
  | none, some i, some j => -(f1 (p none)/2)*B p i j
  | some i, none, some j => α (p none)*δI i j
  | some i, some j, none => α (p none)*δI i j
  | some i, some j, some l => p (some i)*B p j l
  | _, _, _ => 0

theorem gamma_symm (p : Pt k) (a b c : Option (Fin k)) : Γ p a b c = Γ p a c b := by
  cases a <;> cases b <;> cases c <;> simp [Γ,B_symm]

theorem metric_symm (p : Pt k) (a b : Option (Fin k)) : g p a b = g p b a := by
  cases a <;> cases b <;> simp [g,B_symm]

theorem sum_alpha_B (p : Pt k) (ht : f (p none) ≠ 0) (c b : Fin k) :
    (∑ j : Fin k, α (p none)*δI j c * (f (p none)*B p j b)) =
      (f1 (p none)/2)*B p c b := by
  classical
  simp only [δI,mul_ite,ite_mul, mul_zero,zero_mul,mul_one]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold α
  field_simp

theorem gamma_compat_mixed (p : Pt k) (ht : f (p none) ≠ 0)
    (b : Fin k) (c : Option (Fin k)) :
    (∑ j : Option (Fin k), (Γ p j c none*g p j (some b) + Γ p j c (some b)*g p none j)) = 0 := by
  cases c with
  | none => simp [g,Γ,Fintype.sum_option]
  | some c =>
    simp only [g,Γ,Fintype.sum_option,zero_mul,zero_add,mul_one,mul_zero,add_zero]
    rw [sum_alpha_B p ht]
    ring

theorem gamma_compatibility (p : Pt k) (hD : den p ≠ 0) (ht : f (p none) ≠ 0)
    (a b c : Option (Fin k)) :
    pd (fun x => g x a b) p c =
      ∑ j : Option (Fin k), (Γ p j c a*g p j b + Γ p j c b*g p a j) := by
  classical
  cases a with
  | none =>
    cases b with
    | none => cases c <;> simp [pd,g,Γ,Fintype.sum_option]
    | some b =>
      rw [gamma_compat_mixed p ht b c]
      simp [pd,g]
  | some a =>
    cases b with
    | none =>
      calc
        _ = 0 := by simp [pd,g]
        _ = ∑ j : Option (Fin k), (Γ p j c none*g p j (some a) + Γ p j c (some a)*g p none j) :=
          (gamma_compat_mixed p ht a c).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [metric_symm p none j,metric_symm p j (some a)]
          ring
    | some b =>
      cases c with
      | none =>
        rw [pd_g_none p hD]
        simp only [g,Γ,Fintype.sum_option,zero_mul,zero_add,Finset.sum_add_distrib]
        rw [sum_alpha_B p ht a b]
        have hB : (∑ j : Fin k, α (p none) * δI j b * (f (p none) * B p a j)) =
            f1 (p none)/2*B p b a := by
          simp_rw [B_symm p a]
          exact sum_alpha_B p ht b a
        rw [hB,B_symm p b a]
        ring
      | some c =>
        rw [pd_g_some p hD]
        simp only [g,Γ,Fintype.sum_option,mul_zero,add_zero,Finset.sum_add_distrib]
        have hcalc (a b : Fin k) :
            (∑ j : Fin k, p (some j)*B p c a * (f (p none)*B p j b)) =
              B p c a*f (p none)*(p (some b)/den p) := by
          rw [← sum_yB p hD b,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        rw [hcalc a b]
        have hrev : (∑ j : Fin k, p (some j)*B p c b * (f (p none)*B p a j)) =
            B p c b*f (p none)*(p (some a)/den p) := by
          simp_rw [B_symm p a]
          exact hcalc b a
        rw [hrev]
        unfold B
        field_simp
        ring
def axis (t : ℝ) : Pt k := fun a => a.elim t (fun _ => 0)

@[simp] theorem axis_none (t : ℝ) : (axis t : Pt k) none = t := rfl
@[simp] theorem axis_some (t : ℝ) (i : Fin k) : axis t (some i) = 0 := rfl

@[simp] theorem den_axis (t : ℝ) : den (axis t : Pt k) = 1 := by simp [den,r2]
@[simp] theorem B_axis (t : ℝ) (i j : Fin k) : B (axis t) i j = δI i j := by simp [B]

theorem axis_B_deriv (t : ℝ) (a : Option (Fin k)) (i j : Fin k) :
    HasDerivAt (fun s => B (bump (axis t) a s) i j) 0 0 := by
  have h := B_deriv (axis t) (by simp) a i j
  simpa using h

def α' (t : ℝ) : ℝ := (f2 t*(2*f t) - f1 t*(2*f1 t))/(2*f t)^2

theorem deriv_alpha (t : ℝ) (ht : f t ≠ 0) : HasDerivAt α (α' t) t := by
  exact (f1_deriv t).div ((f_deriv t).const_mul 2) (mul_ne_zero (by norm_num) ht)

theorem dΓ_axes_angle (t : ℝ) (a : Option (Fin k)) (i j l : Fin k) :
    pd (fun p => Γ p (some i) (some j) (some l)) (axis t) a =
      (if a = some i then 1 else 0)*δI j l := by
  have h := ((coord_deriv (axis t) a (some i)).mul (axis_B_deriv t a j l)).deriv
  simpa [pd,Γ,bump_at_zero] using h

theorem dΓ_axes_radial (t : ℝ) (a : Option (Fin k)) (i j : Fin k) :
    pd (fun p => Γ p none (some i) (some j)) (axis t) a =
      -(f2 t/2)*(if a = none then 1 else 0)*δI i j := by
  have hf := ((f1_deriv (bump (axis t) a 0 none)).comp 0
    (coord_deriv (axis t) a none)).div_const (-2)
  have hh := (hf.mul (axis_B_deriv t a i j)).deriv
  simp only [Function.comp_def,bump_at_zero,axis_none,B_axis,mul_zero,zero_add] at hh
  change deriv (fun s => -(f1 (bump (axis t) a s none)/2) * B (bump (axis t) a s) i j) 0 = _
  have hh' : (fun s => -(f1 (bump (axis t) a s none)/2) * B (bump (axis t) a s) i j) =
      (fun x => f1 (bump (axis t) a x none) / -2) * (fun s => B (bump (axis t) a s) i j) := by
    funext s
    simp only [Pi.mul_apply]
    ring
  rw [hh',hh]
  ring

theorem dΓ_axes_mixed (t : ℝ) (ht : f t ≠ 0) (a : Option (Fin k)) (i j : Fin k) :
    pd (fun p => Γ p (some i) none (some j)) (axis t) a =
      α' t*(if a = none then 1 else 0)*δI i j := by
  have hf := (deriv_alpha (bump (axis t) a 0 none) (by simpa [bump_at_zero] using ht)).comp 0
    (coord_deriv (axis t) a none)
  simpa [pd,Γ,Function.comp_def,bump_at_zero,mul_assoc] using (hf.mul_const (δI i j)).deriv

def ric (p : Pt k) (a b : Option (Fin k)) : ℝ :=
  ∑ i : Option (Fin k),
    (pd (fun x => Γ x i a b) p i - pd (fun x => Γ x i a i) p b
      + ∑ j : Option (Fin k), (Γ p i i j * Γ p j a b - Γ p i b j * Γ p j a i))

theorem ric_radial_axis (t : ℝ) (ht : f t ≠ 0) :
    ric (axis t : Pt k) none none = -(k:ℝ)*(α' t+α t^2) := by
  unfold ric
  rw [Fintype.sum_option]
  have hNone :
      pd (fun x : Pt k => Γ x none none none) (axis t) none -
          pd (fun x : Pt k => Γ x none none none) (axis t) none +
        (∑ j : Option (Fin k), (Γ (axis t) none none j * Γ (axis t) j none none -
          Γ (axis t) none none j * Γ (axis t) j none none)) = 0 := by simp
  rw [hNone,zero_add]
  have hAll (i : Fin k) :
      pd (fun x => Γ x (some i) none none) (axis t) (some i) -
          pd (fun x => Γ x (some i) none (some i)) (axis t) none +
        (∑ j : Option (Fin k), (Γ (axis t) (some i) (some i) j * Γ (axis t) j none none -
          Γ (axis t) (some i) none j * Γ (axis t) j none (some i))) = -(α' t+α t^2) := by
    classical
    rw [dΓ_axes_mixed t ht none i i,Fintype.sum_option]
    have hSq : (∑ j : Fin k, -(α t * δI i j * (α t * δI j i))) = -(α t)^2 := by
      simp [δI,ite_mul,mul_ite,eq_comm,pow_two]
    change pd (fun _ : Pt k => 0) (axis t) (some i) - _ + _ = _
    simp only [Γ,pd,deriv_const,ite_true,mul_one,axis_none,axis_some,zero_mul,mul_zero,zero_sub,zero_add]
    rw [hSq]
    simp [δI]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hAll i)]
  simp
  ring

theorem ric_tangent_axis (t : ℝ) (ht : f t ≠ 0) (a : Fin k) :
    ric (axis t) (some a) (some a) =
      -(f2 t/2) + (k:ℝ) - 1 + (2-(k:ℝ))*α t*f1 t/2 := by
  classical
  unfold ric
  rw [Fintype.sum_option]
  rw [dΓ_axes_radial]
  have hnone : (∑ j : Option (Fin k),
      (Γ (axis t) none none j * Γ (axis t) j (some a) (some a) -
       Γ (axis t) none (some a) j * Γ (axis t) j (some a) none)) = f1 t/2*α t := by
    rw [Fintype.sum_option]
    simp only [Γ,axis_none,B_axis,zero_mul,zero_sub,zero_add]
    have H (j : Fin k) : -(-(f1 t/2)*δI a j*(α t*δI j a)) =
        if a = j then f1 t/2*α t else 0 := by
      by_cases h : a=j
      · simp [δI,h]
      · simp [δI,h]
    simp_rw [H]
    simp
  rw [hnone]
  have hAll (i : Fin k) :
      pd (fun x => Γ x (some i) (some a) (some a)) (axis t) (some i) -
          pd (fun x => Γ x (some i) (some a) (some i)) (axis t) (some a) +
        (∑ j : Option (Fin k), (Γ (axis t) (some i) (some i) j * Γ (axis t) j (some a) (some a) -
          Γ (axis t) (some i) (some a) j * Γ (axis t) j (some a) (some i))) =
      1-δI a i - α t*f1 t/2 + δI a i*(α t*f1 t/2) := by
    rw [dΓ_axes_angle,dΓ_axes_angle,Fintype.sum_option]
    by_cases h : a=i
    · subst i
      simp [Γ,δI]
    · simp [Γ,δI,h,Ne.symm h]
      ring
  rw [Finset.sum_congr rfl (fun i _ => hAll i)]
  have atwo : pd (fun _ : Pt k => (0:ℝ)) (axis t) (some a) = 0 := by simp [pd]
  change _ - pd (fun _ : Pt k => 0) (axis t) (some a) + _ + _ = _
  rw [atwo]
  simp [δI,Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul]
  ring
theorem ric_radial_value (t : ℝ) (ht : f t ≠ 0) :
    ric (axis t : Pt k) none none = (k:ℝ)/4 := by
  rw [ric_radial_axis t ht]
  have ha : α' t + α t^2 = -(1/4:ℝ) := by
    unfold α' α
    suffices h : (f2 t*(2*f t) - f1 t^2)/(2*f t)^2 = -(1/4:ℝ) by
      rw [← h]
      ring
    rw [f1_sq]
    unfold f2
    field_simp
    ring
  rw [ha]
  ring

theorem ric_tangent_value (t : ℝ) (ht : f t ≠ 0) (a : Fin k) :
    ric (axis t) (some a) (some a) = f t*(k:ℝ)/4 + 3*((k:ℝ)-1)/4 := by
  rw [ric_tangent_axis t ht a]
  have h : α t*f1 t = (1-f t)/2 := by
    unfold α
    calc
      f1 t / (2*f t)*f1 t = f1 t^2/(2*f t) := by ring
      _ = _ := by rw [f1_sq]; field_simp
  rw [show (2-(k:ℝ))*α t*f1 t = (2-(k:ℝ))*(α t*f1 t) by ring,h]
  unfold f2
  ring

theorem f_inside (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : 0 < f t ∧ f t < 1 := by
  have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [ht.2,Real.pi_pos])
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩
  unfold f
  exact ⟨sq_pos_of_pos hs,by nlinarith [Real.sin_sq_add_cos_sq (t/2),sq_pos_of_pos hc]⟩

theorem cone_ricci_not_proportional_on_axis (hk : 2 ≤ k) (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) :
    ¬ ∃ lam : ℝ, ∀ a b, ric (axis t : Pt k) a b = lam*g (axis t) a b := by
  have hf := (f_inside t ht).1.ne'
  let i : Fin k := ⟨0,by omega⟩
  rintro ⟨lam,hlam⟩
  have h1 := hlam none none
  rw [ric_radial_value t hf] at h1
  have hlam0 : lam = (k:ℝ)/4 := by simpa [g,eq_comm] using h1
  have h2 := hlam (some i) (some i)
  rw [ric_tangent_value t hf,hlam0] at h2
  simp [g,δI] at h2
  have hk' : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith

open scoped RealInnerProductSpace
theorem metric_warped_from_cone (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) (u : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y d : E) (hy : ‖y‖ < 1) :
    BaranSpin.coneMetricFormula (f t) (f t • y) (f1 t*u)
        ((f1 t*u) • y + f t • d) =
      u^2 + f t * BaranSpin.ballMetric y d := by
  obtain ⟨hp,h1⟩ := f_inside t ht
  rw [BaranSpin.coneMetric_warped_exact _ _ y d hp h1 hy]
  rw [mul_pow,f1_sq]
  field_simp [hp.ne',sub_ne_zero.mpr h1.ne']
open Matrix

def coords (p : Pt k) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => p (some i))

theorem coord_norm (p : Pt k) : ‖coords p‖^2 = r2 p := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coords,r2,Real.norm_eq_abs,sq_abs]

theorem B_matrix (p : Pt k) (i j : Fin k) :
    B p i j = BaranSpin.ballMatrix (fun u => p (some u)) i j := by
  simp only [B,δI,BaranSpin.ballMatrix,BaranSpin.rad2,den,r2,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,vecMulVec_apply,smul_eq_mul]
  ring

theorem inverseB_matrix (p : Pt k) (i j : Fin k) :
    BI p i j = BaranSpin.inverseBallMatrix (fun u => p (some u)) i j := by
  simp [BI,δI,BaranSpin.inverseBallMatrix,Matrix.one_apply,vecMulVec_apply]

theorem g_inverse (p : Pt k) (hD : r2 p < 1) (hf : f (p none) ≠ 0) (a b : Option (Fin k)) :
    (∑ j : Option (Fin k), gi p a j * g p j b) = if a = b then 1 else 0 := by
  classical
  cases a with
  | none => cases b <;> simp [gi,g,Fintype.sum_option]
  | some a =>
    cases b with
    | none => simp [gi,g,Fintype.sum_option]
    | some b =>
      simp only [Fintype.sum_option,gi,g,zero_mul,zero_add,Option.some.injEq]
      have hh : (∑ j, BI p a j * B p j b) = δI a b := by
        have hMul := BaranSpin.ballMatrix_mul_inverse (fun i => p (some i)) hD
        have h := congrArg (fun m : Matrix (Fin k) (Fin k) ℝ => m b a) hMul
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        have hBI (i j : Fin k) : BI p i j = BI p j i := by
          by_cases e : i=j
          · subst j; rfl
          · simp [BI,δI,e,Ne.symm e,mul_comm]
        rw [show (if b=a then (1:ℝ) else 0) = δI a b by simp [δI,eq_comm]] at h
        calc
          _ = ∑ j, B p b j * BI p j a := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hBI a j,B_symm p j b,mul_comm]
          _ = _ := by simpa only [B_matrix,inverseB_matrix] using h
      change _ = δI a b
      rw [← hh]
      apply Finset.sum_congr rfl
      intro j _
      field_simp

theorem metric_quad (p v : Pt k) :
    (∑ a : Option (Fin k), ∑ b : Option (Fin k), v a * (g p a b * v b)) =
      (v none)^2 + f (p none)*BaranSpin.ballMetric (coords p) (coords v) := by
  rw [BaranSpin.euclidean_ballMetric_matrix,Fintype.sum_option]
  simp only [Matrix.mulVec,dotProduct]
  have hn : (∑ b : Option (Fin k), v none*(g p none b*v b)) = (v none)^2 := by
    simp [Fintype.sum_option,g,pow_two]
  rw [hn,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_option]
  simp only [g,zero_mul,mul_zero,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change v (some a) * (f (p none) * B p a b * v (some b)) =
    f (p none) * (v (some a) * (BaranSpin.ballMatrix (fun i => p (some i)) a b * v (some b)))
  rw [← B_matrix]
  ring

theorem chart_cone_pullback (p v : Pt k) (ht : p none ∈ Ioo 0 Real.pi) (hy : r2 p < 1) :
    BaranSpin.coneMetricFormula (f (p none)) (f (p none) • coords p)
      (f1 (p none)*v none) ((f1 (p none)*v none) • coords p + f (p none) • coords v) =
    (∑ a : Option (Fin k), ∑ b : Option (Fin k), v a * (g p a b * v b)) := by
  have hY : ‖coords p‖ < 1 := by nlinarith [coord_norm p, norm_nonneg (coords p)]
  rw [metric_warped_from_cone _ ht _ _ _ hY,metric_quad]
def christoffelFromMetric (p : Pt k) (i a b : Option (Fin k)) : ℝ :=
  (∑ j : Option (Fin k), gi p i j *
    (pd (fun q => g q b j) p a + pd (fun q => g q a j) p b - pd (fun q => g q a b) p j))/2

theorem gamma_is_levi_civita (p : Pt k) (hD : r2 p < 1) (hf : f (p none) ≠ 0)
    (i a b : Option (Fin k)) : christoffelFromMetric p i a b = Γ p i a b := by
  classical
  have hd : den p ≠ 0 := (sub_pos.mpr hD).ne'
  have hKos (j : Option (Fin k)) :
      pd (fun q => g q b j) p a + pd (fun q => g q a j) p b - pd (fun q => g q a b) p j =
        2*(∑ m : Option (Fin k), Γ p m a b*g p m j) := by
    rw [gamma_compatibility p hd hf b j a,
      gamma_compatibility p hd hf a j b,
      gamma_compatibility p hd hf a b j, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [gamma_symm p m b a,gamma_symm p m j a,gamma_symm p m j b,
      metric_symm p a m,metric_symm p b m]
    ring
  unfold christoffelFromMetric
  simp_rw [hKos,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hRow (m : Option (Fin k)) :
      (∑ j : Option (Fin k), gi p i j*(2*(Γ p m a b*g p m j))) =
          (2*Γ p m a b)*(if i=m then 1 else 0) := by
    rw [← g_inverse p hD hf,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [metric_symm p m j]
    ring
  simp_rw [hRow,mul_ite,mul_zero,mul_one]
  rw [Finset.sum_ite_eq]
  simp

def ricFromMetric (p : Pt k) (a b : Option (Fin k)) : ℝ :=
  ∑ i : Option (Fin k),
    (pd (fun x => christoffelFromMetric x i a b) p i -
      pd (fun x => christoffelFromMetric x i a i) p b +
      ∑ j : Option (Fin k),
        (christoffelFromMetric p i i j * christoffelFromMetric p j a b -
        christoffelFromMetric p i b j * christoffelFromMetric p j a i))

theorem derivative_christoffel_identification (p : Pt k)
    (ht : p none ∈ Ioo 0 Real.pi) (hD : r2 p < 1)
    (d i a b : Option (Fin k)) :
    pd (fun q => christoffelFromMetric q i a b) p d = pd (fun q => Γ q i a b) p d := by
  have hc (j : Option (Fin k)) : Continuous (fun t => bump p d t j) := by
    unfold bump
    split <;> fun_prop
  have hcR : Continuous (fun t => r2 (bump p d t)) :=
    continuous_finset_sum _ (fun i _ => (hc (some i)).pow 2)
  have ho : ∀ᶠ t : ℝ in nhds 0, bump p d t none ∈ Ioo 0 Real.pi :=
    (hc none).continuousAt (isOpen_Ioo.mem_nhds (by rwa [bump_at_zero]))
  have hb : ∀ᶠ t : ℝ in nhds 0, r2 (bump p d t) < 1 :=
    hcR.continuousAt (Iio_mem_nhds (by rwa [bump_at_zero]))
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ho,hb] with t hat hbt
  exact gamma_is_levi_civita _ hbt (f_inside _ hat).1.ne' i a b

theorem ric_from_metric_eq (p : Pt k) (ht : p none ∈ Ioo 0 Real.pi) (hD : r2 p < 1)
    (a b : Option (Fin k)) : ricFromMetric p a b = ric p a b := by
  unfold ricFromMetric ric
  simp_rw [derivative_christoffel_identification p ht hD,
    gamma_is_levi_civita p hD (f_inside _ ht).1.ne']

/-- The Ricci tensor of the explicitly derived Levi-Civita coordinates
    is not proportional to the solid-cone metric in dimension k+1 ≥ 3. -/
theorem explicit_cone_not_einstein (hk : 2 ≤ k) :
    (∀ p v : Pt k, p none ∈ Ioo 0 Real.pi → r2 p < 1 →
      BaranSpin.coneMetricFormula (f (p none)) (f (p none) • coords p)
        (f1 (p none)*v none) ((f1 (p none)*v none) • coords p + f (p none) • coords v) =
      (∑ a : Option (Fin k), ∑ b : Option (Fin k), v a * (g p a b * v b))) ∧
    (∀ p : Pt k, p none ∈ Ioo 0 Real.pi → r2 p < 1 → ∀ i a b,
      christoffelFromMetric p i a b = Γ p i a b) ∧
    (∀ t ∈ Ioo 0 Real.pi, ¬ ∃ lam : ℝ, ∀ a b,
      ricFromMetric (axis t : Pt k) a b = lam*g (axis t) a b) := by
  refine ⟨fun p v ht hy => chart_cone_pullback p v ht hy,
    fun p ht hy => gamma_is_levi_civita p hy (f_inside _ ht).1.ne',
    ?_⟩
  intro t ht he
  apply cone_ricci_not_proportional_on_axis hk t ht
  obtain ⟨lam,hlam⟩ := he
  refine ⟨lam,fun a b => ?_⟩
  rw [← ric_from_metric_eq (axis t : Pt k) (by simpa using ht) (by simp [r2])]
  exact hlam a b
end ConeEinstein



