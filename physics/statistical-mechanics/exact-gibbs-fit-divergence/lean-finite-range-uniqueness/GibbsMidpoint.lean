import GibbsTransferPressure
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] [Nonempty V]
variable (s t : E → V)
noncomputable def midpoint (f g : E → ℝ) (e : E) : ℝ := (f e + g e)/2
noncomputable def edgeWeight (f : E → ℝ) (u : V → ℝ) (l : ℝ) (e : E) : ℝ :=
  Real.exp (-f e) * u (t e) / (l*u (s e))

theorem edgeWeight_sum (f : E → ℝ) (u : V → ℝ) (l : ℝ)
    (hu : ∀ i, 0 < u i) (hl : 0 < l)
    (he : ∀ i, matApply (transfer s t f) u i = l*u i) (i : V) :
    (∑ e : E, if s e=i then edgeWeight s t f u l e else 0) = 1 := by
  classical
  have hm := he i
  rw [matApply_transfer_edges] at hm
  have hh : (∑ e : E, if s e=i then edgeWeight s t f u l e else 0) =
      (∑ e : E, if s e=i then Real.exp (-f e)*u (t e) else 0)/(l*u i) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : s e=i <;> simp [h,edgeWeight]
  rw [hh,hm,div_self (mul_pos hl (hu i)).ne']

theorem midpoint_edge_factor (f g : E → ℝ) (u v : V → ℝ) (l m : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hl : 0 < l) (hm : 0 < m)
    (e : E) :
    Real.exp (-midpoint f g e) * (Real.sqrt (u (t e))*Real.sqrt (v (t e))) =
      (Real.sqrt l*Real.sqrt m) * (Real.sqrt (u (s e))*Real.sqrt (v (s e))) *
        (Real.sqrt (edgeWeight s t f u l e) * Real.sqrt (edgeWeight s t g v m e)) := by
  have hf₁ : 0 < Real.exp (-f e) * u (t e) := mul_pos (Real.exp_pos _) (hu _)
  have hg₁ : 0 < Real.exp (-g e) * v (t e) := mul_pos (Real.exp_pos _) (hv _)
  have ha : 0 < Real.sqrt l * Real.sqrt (u (s e)) :=
    mul_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr (hu _))
  have hb : 0 < Real.sqrt m * Real.sqrt (v (s e)) :=
    mul_pos (Real.sqrt_pos.mpr hm) (Real.sqrt_pos.mpr (hv _))
  have h_exp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a/2) := by
    have h_sq : Real.exp a = (Real.exp (a/2))^2 := by
      rw [pow_two,← Real.exp_add]; congr 1; ring
    rw [h_sq,Real.sqrt_sq (Real.exp_pos _).le]
  unfold edgeWeight
  rw [Real.sqrt_div hf₁.le,Real.sqrt_div hg₁.le,
    Real.sqrt_mul (Real.exp_pos _).le,Real.sqrt_mul (Real.exp_pos _).le,
    Real.sqrt_mul hl.le,Real.sqrt_mul hm.le,h_exp,h_exp]
  have hmid : -(midpoint f g e) = -f e/2 + -g e/2 := by unfold midpoint;ring
  rw [hmid,Real.exp_add]
  field_simp [(Real.sqrt_pos.mpr (hu (s e))).ne', (Real.sqrt_pos.mpr (hv (s e))).ne',
    (Real.sqrt_pos.mpr hl).ne', (Real.sqrt_pos.mpr hm).ne']
  <;> ring

theorem midpoint_pointwise_le (f g : E → ℝ) (u v : V → ℝ) (l m : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hl : 0 < l) (hm : 0 < m)
    (he : ∀ i, matApply (transfer s t f) u i = l*u i)
    (hg : ∀ i, matApply (transfer s t g) v i = m*v i) :
    ∀ i,
      matApply (transfer s t (midpoint f g)) (fun j => Real.sqrt (u j)*Real.sqrt (v j)) i ≤
      (Real.sqrt l*Real.sqrt m) * (Real.sqrt (u i)*Real.sqrt (v i)) ∧
      (∀ e, s e=i → edgeWeight s t f u l e ≠ edgeWeight s t g v m e →
        matApply (transfer s t (midpoint f g)) (fun j => Real.sqrt (u j)*Real.sqrt (v j)) i <
          (Real.sqrt l*Real.sqrt m) * (Real.sqrt (u i)*Real.sqrt (v i))) := by
  intro i
  classical
  let P (e) := if s e=i then edgeWeight s t f u l e else 0
  let Q (e) := if s e=i then edgeWeight s t g v m e else 0
  have hP : ∑ e, P e = 1 := edgeWeight_sum s t f u l hu hl he i
  have hQ : ∑ e, Q e = 1 := edgeWeight_sum s t g v m hv hm hg i
  have p₀ (e) : 0 ≤ P e := by
    dsimp [P,edgeWeight]
    split
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hu _).le) (mul_nonneg hl.le (hu _).le)
    · exact le_rfl
  have q₀ (e) : 0 ≤ Q e := by
    dsimp [Q,edgeWeight]
    split
    · exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hv _).le) (mul_nonneg hm.le (hv _).le)
    · exact le_rfl
  let R (e) := (P e + Q e)/2
  let W (e) := Real.sqrt (P e) * Real.sqrt (Q e)
  have hlower (e) : W e ≤ R e := by
    dsimp [W,R]
    nlinarith [Real.sq_sqrt (p₀ e),Real.sq_sqrt (q₀ e),sq_nonneg (Real.sqrt (P e)-Real.sqrt (Q e))]
  have hstrict (e) (hne : P e ≠ Q e) : W e < R e := by
    have hh : Real.sqrt (P e) ≠ Real.sqrt (Q e) := by
      intro h
      apply hne
      rw [← Real.sq_sqrt (p₀ e), ← Real.sq_sqrt (q₀ e), h]
    dsimp [W,R]
    nlinarith [Real.sq_sqrt (p₀ e),Real.sq_sqrt (q₀ e),sq_pos_of_ne_zero (sub_ne_zero.mpr hh)]
  let C := (Real.sqrt l*Real.sqrt m) * (Real.sqrt (u i)*Real.sqrt (v i))
  have hC : 0 < C := mul_pos (mul_pos (Real.sqrt_pos.mpr hl) (Real.sqrt_pos.mpr hm))
    (mul_pos (Real.sqrt_pos.mpr (hu i)) (Real.sqrt_pos.mpr (hv i)))
  have hR : ∑ e, R e = 1 := by dsimp [R]; rw [← Finset.sum_div,Finset.sum_add_distrib,hP,hQ]; norm_num
  have hval :
      matApply (transfer s t (midpoint f g)) (fun j => Real.sqrt (u j)*Real.sqrt (v j)) i =
        C * ∑ e, W e := by
    rw [matApply_transfer_edges,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : s e=i
    · have h := midpoint_edge_factor s t f g u v l m hu hv hl hm e
      simpa [hh,C,W,P,Q] using h
    · simp [hh,W,P,Q]
  constructor
  · rw [hval]
    change C * (∑ e, W e) ≤ C
    have hh : ∑ e, W e ≤ 1 := by rw [← hR]; exact Finset.sum_le_sum (fun e _ => hlower e)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hC.le
  · intro e he' hne
    rw [hval]
    change C * (∑ e, W e) < C
    have hh : ∑ e, W e < 1 := by
      rw [← hR]
      exact Finset.sum_lt_sum (fun e _ => hlower e)
        ⟨e,Finset.mem_univ _,hstrict e (by simpa [P,Q,he'] using hne)⟩
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hC
end GibbsFit
