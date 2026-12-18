import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
open Set
namespace MZSample

noncomputable def zBern (p t : ℝ) : ℝ := (1-p)+p*Real.exp t

theorem zBern_pos {p : ℝ} (hp : 0≤p) (hP : p≤1) (t : ℝ) :
    0<zBern p t := by
  unfold zBern
  by_cases h : p=0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hP)
      (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) (Real.exp_pos t))

theorem zBern_deriv (p t : ℝ) :
    HasDerivAt (zBern p) (p*Real.exp t) t := by
  unfold zBern
  exact ((Real.hasDerivAt_exp t).const_mul p).const_add _

noncomputable def upperSlope (p t : ℝ) : ℝ := t/4+p-(p*Real.exp t)/(zBern p t)
noncomputable def upperLog (p t : ℝ) : ℝ := t^2/8+p*t-Real.log (zBern p t)

theorem upperSlope_deriv {p : ℝ} (hp : 0≤p) (hP : p≤1) (t : ℝ) :
    HasDerivAt (upperSlope p)
      (1/4 - (p*Real.exp t)*(1-p)/(zBern p t)^2) t := by
  unfold upperSlope
  have h := (((hasDerivAt_id t).div_const 4).add_const p).sub
    (((Real.hasDerivAt_exp t).const_mul p).div (zBern_deriv p t) (zBern_pos hp hP t).ne')
  convert h using 1
  unfold zBern
  ring

theorem upperLog_deriv {p : ℝ} (hp : 0≤p) (hP : p≤1) (t : ℝ) :
    HasDerivAt (upperLog p) (upperSlope p t) t := by
  unfold upperLog upperSlope
  have h := ((((hasDerivAt_id t).pow 2).div_const 8).add
    ((hasDerivAt_id t).const_mul p)).sub ((zBern_deriv p t).log (zBern_pos hp hP t).ne')
  convert h using 1 <;> simp only [id_eq,pow_one,one_mul,mul_one]
  ring

theorem upperSlope_mono {p : ℝ} (hp : 0≤p) (hP : p≤1) : Monotone (upperSlope p) := by
  apply monotoneOn_univ.mp
  apply monotoneOn_of_deriv_nonneg (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  · exact (fun t _ => (upperSlope_deriv hp hP t).continuousAt.continuousWithinAt)
  · intro t _
    exact (upperSlope_deriv hp hP t).differentiableAt.differentiableWithinAt
  · intro t _
    rw [(upperSlope_deriv hp hP t).deriv,sub_nonneg]
    apply (div_le_iff₀ (pow_pos (zBern_pos hp hP t) _)).mpr
    unfold zBern
    nlinarith [sq_nonneg ((1-p)-p*Real.exp t)]

theorem bernoulli_log_mgf {p t : ℝ} (hp : 0≤p) (hP : p≤1) (ht : 0≤t) :
    Real.log (zBern p t)-p*t ≤ t^2/8 := by
  have hz : zBern p 0=1 := by simp [zBern]
  have hs : upperSlope p 0=0 := by simp [upperSlope,hz]
  have hm : MonotoneOn (upperLog p) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (fun x _ => (upperLog_deriv hp hP x).continuousAt.continuousWithinAt)
    · intro x _
      exact (upperLog_deriv hp hP x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(upperLog_deriv hp hP x).deriv,←hs]
      exact upperSlope_mono hp hP (interior_subset hx)
  have h := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  unfold upperLog at h
  simp [hz] at h
  linarith

theorem exp_chord (s x : ℝ) (hx : 0≤x) (hX : x≤1) :
    Real.exp (s*x) ≤ (1-x)+x*Real.exp s := by
  have H := convexOn_exp.2 (show (0:ℝ) ∈ univ by trivial)
    (show s∈univ by trivial) (show 0≤1-x by linarith) hx (show 1-x+x=1 by ring)
  simpa [smul_eq_mul,mul_comm x s] using H

theorem bounded_mgf {A : Type*} [Fintype A] (q f : A → ℝ)
    (hq : ∀ x,0≤q x) (hs : ∑ x,q x=1)
    (hf0 : ∀ x,0≤f x) (hf1 : ∀ x,f x≤1) (t : ℝ) (ht : 0≤t) :
    let p := ∑ x,q x*f x
    (∑ x,q x*Real.exp (t*(f x-p))) ≤ Real.exp (t^2/8) := by
  let p := ∑ x,q x*f x
  have hp : 0≤p := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hf0 i)
  have hP : p≤1 := calc
    _ ≤ ∑ x,q x := Finset.sum_le_sum fun i _ => by
      exact mul_le_of_le_one_right (hq i) (hf1 i)
    _ = _ := hs
  change (∑ x,q x*Real.exp (t*(f x-p))) ≤ _
  have he (x : A) : Real.exp (t*(f x-p)) =
      Real.exp (-p*t)*Real.exp (t*f x) := by rw [←Real.exp_add]; congr 1; ring
  have hb : (∑ x,q x*Real.exp (t*f x)) ≤ zBern p t := by
    calc
      _ ≤ ∑ x,q x*((1-f x)+f x*Real.exp t) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (exp_chord t (f i) (hf0 i) (hf1 i)) (hq i))
      _ = _ := by
        simp only [zBern, mul_add,mul_sub, mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← mul_assoc,← Finset.sum_mul,hs,p]
  calc
    _ = Real.exp (-p*t)*(∑ x,q x*Real.exp (t*f x)) := by simp only [he, Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    _ ≤ Real.exp (-p*t)*zBern p t := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [←Real.exp_log (zBern_pos hp hP t),←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [bernoulli_log_mgf hp hP ht])

end MZSample
