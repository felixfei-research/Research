import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open scoped BigOperators RealInnerProductSpace
namespace CircumradiusContact
variable {I E : Type*} [Fintype I] [Nonempty I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem probe (κ r : ℝ) (hκ : 0<κ) (h : Real.pi/2 < κ*r) :
    ∃ q : ℝ, 0<q ∧ q<r ∧ Real.pi/2<κ*q ∧ κ*q<Real.pi := by
  have hl : 0<Real.pi/(2*κ) := div_pos Real.pi_pos (by linarith)
  have h₁ : Real.pi/(2*κ)<r := by
    rw [div_lt_iff₀ (show 0<2*κ by linarith)]
    linarith
  have h₂ : Real.pi/(2*κ)<Real.pi/κ := by
    rw [lt_div_iff₀ hκ]
    have he : Real.pi/(2*κ)*κ=Real.pi/2 := by field_simp
    linarith [Real.pi_pos]
  obtain ⟨q,hq₀,hq₁⟩ := exists_between (lt_min h₁ h₂)
  have hqr := lt_of_lt_of_le hq₁ (min_le_left r (Real.pi/κ))
  have hqκ := lt_of_lt_of_le hq₁ (min_le_right r (Real.pi/κ))
  rw [lt_div_iff₀ hκ] at hqκ
  have hqpos := lt_trans hl hq₀
  rw [div_lt_iff₀ (show 0<2*κ by linarith)] at hq₀
  exact ⟨q,hqpos,hqr,by linarith,by rwa [mul_comm]⟩

theorem ray_positive_slope (κ q u v slope remainder : ℝ)
    (hκ : 0<κ) (hlo : Real.pi/2<κ*q) (hhi : κ*q<Real.pi)
    (hu : 0<u) (hv : 0<v) (hrem : 0≤remainder)
    (hD : v=u*Real.cos (κ*q)+slope*(Real.sin (κ*q)/κ)-remainder) :
    0<slope := by
  have hs : 0 < Real.sin (κ*q)/κ :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hhi) hκ
  have hc : Real.cos (κ*q) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by exact hlo) (by linarith [Real.pi_pos])
  have hneg := mul_neg_of_pos_of_neg hu hc
  by_contra! h
  have hm := mul_nonpos_of_nonpos_of_nonneg h hs.le
  linarith only [hm,hneg,hv,hD,hrem]

theorem balanced_no_positive (a slope : I → ℝ) (e : I → E) (g : E)
    (ha : ∀ i, 0<a i) (hs : ∀ i, 0<slope i)
    (hupper : ∀ i, slope i ≤ ⟪g,e i⟫)
    (hbal : (∑ i, a i • e i)=0) : False := by
  have hlo : 0 < ∑ i, a i*slope i :=
    Finset.sum_pos (fun i _ => mul_pos (ha i) (hs i)) Finset.univ_nonempty
  have hhi : (∑ i, a i*slope i) ≤ ∑ i, a i*⟪g,e i⟫ :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hupper i) (ha i).le)
  have hz : (∑ i, a i*⟪g,e i⟫)=0 := by
    have he := congrArg (fun v : E => ⟪g,v⟫) hbal
    simpa [inner_sum, real_inner_smul_right] using he
  linarith

theorem upper_phase (κ r : ℝ) (a u slope : I → ℝ) (e : I → E) (g : E)
    (hκ : 0<κ) (ha : ∀ i, 0<a i) (hu : ∀ i, 0<u i)
    (hupper : ∀ i, slope i ≤ ⟪g,e i⟫) (hbal : (∑ i, a i • e i)=0)
    (V Rem : I → ℝ → ℝ)
    (hRay : ∀ i q, 0<q → q<r → κ*q<Real.pi →
      0<V i q ∧ 0≤Rem i q ∧
      V i q=u i*Real.cos (κ*q)+slope i*(Real.sin (κ*q)/κ)-Rem i q) :
    κ*r ≤ Real.pi/2 := by
  by_contra! h
  obtain ⟨q,hq,hqr,hlo,hhi⟩ := probe κ r hκ h
  apply balanced_no_positive a slope e g ha _ hupper hbal
  intro i
  obtain ⟨hv,hr,hD⟩ := hRay i q hq hqr hhi
  exact ray_positive_slope κ q (u i) (V i q) (slope i) (Rem i q) hκ hlo hhi (hu i) hv hr hD
#print axioms upper_phase
end CircumradiusContact
