import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open Set MeasureTheory
namespace GraftSeparation

noncomputable def drift (R : ℝ → ℝ) (x : ℝ) : ℝ := 1/(2*R x)

theorem comparison (R1 R2 W : ℝ → ℝ) (b1 b2 t : ℝ)
    (ht : 0 ≤ t) (hb : b1 < b2) (h1 : R1 0 = b1) (h2 : R2 0 = b2)
    (hc1 : Continuous R1) (hc2 : Continuous R2)
    (hp1 : ∀ x ∈ Icc 0 t, 0 < R1 x) (hp2 : ∀ x ∈ Icc 0 t, 0 < R2 x)
    (he1 : ∀ x ∈ Icc 0 t, R1 x = b1+W x-∫ s in 0..x, drift R1 s)
    (he2 : ∀ x ∈ Icc 0 t, R2 x = b2+W x-∫ s in 0..x, drift R2 s) :
    b2-b1 ≤ R2 t-R1 t := by
  let Δ := b2-b1
  let f : ℝ → ℝ := fun x => R1 x-R2 x
  have hΔ : 0 < Δ := sub_pos.mpr hb
  have hf : Continuous f := hc1.sub hc2
  have hf0 : f 0 = -Δ := by dsimp [f,Δ]; linarith
  have force (x : ℝ) (hx : x∈ Icc 0 t) (horder : ∀ y ∈ Icc 0 x, R1 y ≤ R2 y) :
      Δ ≤ R2 x-R1 x := by
    have hint (R : ℝ → ℝ) (hR : Continuous R)
        (hp : ∀ y ∈ Icc 0 t, 0 < R y) : IntervalIntegrable (drift R) volume 0 x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      unfold drift
      have hcont : ContinuousOn (fun y => (2*R y)⁻¹) (Icc 0 x) :=
        ((continuous_const.mul hR).continuousOn).inv₀
          (fun y hy => mul_ne_zero (by norm_num)
            (ne_of_gt (hp y ⟨hy.1, le_trans hy.2 hx.2⟩)))
      simpa only [one_div] using hcont
    have hi := intervalIntegral.integral_mono_on hx.1 (hint R2 hc2 hp2) (hint R1 hc1 hp1)
      (fun y hy => show drift R2 y ≤ drift R1 y from
        div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by norm_num) (hp1 y ⟨hy.1,le_trans hy.2 hx.2⟩))
          (mul_le_mul_of_nonneg_left (horder y hy) (by norm_num)))
    dsimp [Δ]
    linarith only [hi,he1 x hx,he2 x hx]
  have nohit : ¬ ∃ x ∈ Icc 0 t, f x = -Δ/2 := by
    intro hex
    let E := Icc (0:ℝ) t ∩ {x | f x = -Δ/2}
    have hclosed : IsClosed {x | f x = -Δ/2} := isClosed_eq hf continuous_const
    have hc : IsCompact E := isCompact_Icc.inter_right hclosed
    obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn (show E.Nonempty from hex)
      (continuous_id.continuousOn)
    have hbefore : ∀ y ∈ Icc 0 x, R1 y ≤ R2 y := by
      intro y hy
      by_contra! hgt
      have hy' : -Δ/2 ∈ Icc (f 0) (f y) := by
        rw [hf0]
        exact ⟨by linarith,by dsimp [f]; linarith⟩
      obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hy.1 hf.continuousOn hy'
      have hzE : z ∈ E := ⟨⟨hz.1,le_trans (le_trans hz.2 hy.2) hx.1.2⟩,hfz⟩
      have hzx : x ≤ z := hmin hzE
      have hyx : y=x := le_antisymm hy.2 (le_trans hzx hz.2)
      subst y
      have hfx : f x = -Δ/2 := hx.2
      dsimp [f] at hfx
      linarith
    have hforce := force x hx.1 hbefore
    have hfx : f x = -Δ/2 := hx.2
    dsimp [f] at hfx
    linarith
  apply force t ⟨ht,le_rfl⟩
  intro y hy
  by_contra! hgt
  have hh : -Δ/2 ∈ Icc (f 0) (f y) := by
    rw [hf0]
    exact ⟨by linarith, by dsimp [f]; linarith⟩
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hy.1 hf.continuousOn hh
  exact nohit ⟨z,⟨hz.1,le_trans hz.2 hy.2⟩,hfz⟩
theorem zero_strictly_before (R1 R2 W : ℝ → ℝ) (b1 b2 T : ℝ)
    (hT : 0 ≤ T) (hb1 : 0 < b1) (hb : b1 < b2)
    (h1 : R1 0=b1) (h2 : R2 0=b2) (hzero : R2 T=0)
    (hc1 : Continuous R1) (hc2 : Continuous R2)
    (hn1 : ∀ x ∈ Icc 0 T, 0 ≤ R1 x)
    (he1 : ∀ x ∈ Icc 0 T, 0 < R1 x → R1 x=b1+W x-∫ s in 0..x, drift R1 s)
    (he2 : ∀ x ∈ Icc 0 T, 0 < R2 x → R2 x=b2+W x-∫ s in 0..x, drift R2 s) :
    ∃ x ∈ Ico 0 T, R1 x=0 := by
  by_contra! hn
  let δ := (b2-b1)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let f := fun x => -R2 x
  have hf : Continuous f := hc2.neg
  have hin : -δ ∈ Icc (f 0) (f T) := by
    dsimp [f]
    rw [h2,hzero]
    constructor <;> dsimp [δ] <;> linarith
  have hnE := intermediate_value_Icc hT hf.continuousOn hin
  let E := Icc (0:ℝ) T ∩ {x | f x = -δ}
  have hcE : IsCompact E := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨x,hx,hmin⟩ := hcE.exists_isMinOn (show E.Nonempty from hnE)
    (continuous_id.continuousOn)
  have hxδ : R2 x = δ := by have hh : f x = -δ := hx.2; exact neg_injective hh
  have hxT : x<T := by
    apply lt_of_le_of_ne hx.1.2
    intro h
    rw [h,hzero] at hxδ
    linarith
  have lp (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < R1 y :=
    lt_of_le_of_ne (hn1 y ⟨hy.1, le_trans hy.2 hx.1.2⟩)
      (Ne.symm (hn y ⟨hy.1,lt_of_le_of_lt hy.2 hxT⟩))
  have up (y : ℝ) (hy : y ∈ Icc 0 x) : 0 < R2 y := by
    by_contra! hny
    have hy' : -δ ∈ Icc (f 0) (f y) := by
      dsimp [f]
      rw [h2]
      constructor <;> dsimp [δ] <;> linarith
    obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hy.1 hf.continuousOn hy'
    have hzE : z ∈ E := ⟨⟨hz.1,le_trans (le_trans hz.2 hy.2) hx.1.2⟩,hfz⟩
    have hyx : y=x := le_antisymm hy.2 (le_trans (hmin hzE) hz.2)
    rw [hyx,hxδ] at hny
    exact (not_le_of_gt hδ) hny
  have hcmp := comparison R1 R2 W b1 b2 x hx.1.1 hb h1 h2 hc1 hc2 lp up
    (fun y hy => he1 y ⟨hy.1,le_trans hy.2 hx.1.2⟩ (lp y hy))
    (fun y hy => he2 y ⟨hy.1,le_trans hy.2 hx.1.2⟩ (up y hy))
  have hpx := lp x ⟨hx.1.1,le_rfl⟩
  rw [hxδ] at hcmp
  dsimp [δ] at hcmp
  linarith

/-- The arc and descendant geometry enter through explicit hypotheses. -/
theorem at_most_one_exceptional {V : Type*} (R : ℝ → V → ℝ)
    (strictAncestor : V → V → Prop) (neighborhood : V → Set V)
    (absorbs : ∀ b x y, strictAncestor x y → R b x = 0 → ∀ z ∈ neighborhood y, R b z=0)
    (strictPrior : ∀ b1 b2, 0 < b1 → b1<b2 → ∀ y, R b2 y=0 →
      ∃ x, strictAncestor x y ∧ R b1 x=0)
    (b1 b2 : ℝ)
    (h1 : 0 < b1 ∧ (∃ y, R b1 y=0) ∧ ¬∃ y, ∀ z ∈ neighborhood y, R b1 z=0)
    (h2 : 0 < b2 ∧ (∃ y, R b2 y=0) ∧ ¬∃ y, ∀ z ∈ neighborhood y, R b2 z=0) :
    b1=b2 := by
  rcases lt_trichotomy b1 b2 with h|h|h
  · obtain ⟨y,hy⟩ := h2.2.1
    obtain ⟨x,hxy,hx⟩ := strictPrior b1 b2 h1.1 h y hy
    exact False.elim (h1.2.2 ⟨y, absorbs b1 x y hxy hx⟩)
  · exact h
  · obtain ⟨y,hy⟩ := h1.2.1
    obtain ⟨x,hxy,hx⟩ := strictPrior b2 b1 h2.1 h y hy
    exact False.elim (h2.2.2 ⟨y, absorbs b2 x y hxy hx⟩)

#print axioms zero_strictly_before
#print axioms at_most_one_exceptional

#print axioms comparison
end GraftSeparation
