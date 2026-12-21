import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cancellation needed for mixing of anchored isotropic fBM blocks.
The mixed increment of the radial covariance term is bounded by
a constant times the separation to power (2H-2), uniformly in direction.
The first-order terms cancel down to the fixed inner product of the two
offsets; estimating two first differences independently would not suffice
for (H>1/2). -/

open Bornology Filter Function Set
open scoped InnerProductSpace Topology

namespace CriticalRange
noncomputable section

private def shiftedPowerCurvature (H : ℝ) : ℝ :=
  |H| * (|H-1| * (1/2 : ℝ) ^ ((H-1)-1))

private theorem shiftedPowerCurvature_nonneg (H : ℝ) :
    0 ≤ shiftedPowerCurvature H := by
  unfold shiftedPowerCurvature
  positivity

private theorem shiftedPow_deriv (p u : ℝ) (hu : u ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    HasDerivAt (fun z : ℝ => (1+z)^p) (p*(1+u)^(p-1)) u := by
  have harg : 0 < 1+u := by linarith [hu.1]
  have hs : HasDerivAt (fun z : ℝ => 1+z) 1 u :=
    (hasDerivAt_const_add_iff (1 : ℝ)).2 (hasDerivAt_id' u)
  have h := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl harg.ne')).comp u hs
  simpa only [Function.comp_apply, mul_one] using h

private theorem shiftedPower_quadratic_remainder (H : ℝ) (hH : H < 1) (u : ℝ)
    (hu : |u| ≤ (1/2 : ℝ)) :
    |(1+u)^H - 1 - H*u| ≤ shiftedPowerCurvature H * u^2 := by
  let S : Set ℝ := Icc (-(1/2 : ℝ)) (1/2)
  have h0 : (0 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have xu : u ∈ S := abs_le.mp hu
  let g' : ℝ → ℝ := fun z => H*(1+z)^(H-1)
  let g'' : ℝ → ℝ := fun z => H*((H-1)*(1+z)^((H-1)-1))
  have hderiv (z : ℝ) (hz : z ∈ S) : HasDerivAt g' (g'' z) z :=
    (shiftedPow_deriv (H-1) z hz).const_mul H
  have hbound (z : ℝ) (hz : z ∈ S) : ‖g'' z‖ ≤ shiftedPowerCurvature H := by
    have hb : (1/2 : ℝ) ≤ 1+z := by linarith [hz.1]
    have hp : (1+z)^((H-1)-1) ≤ (1/2 : ℝ)^((H-1)-1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by linarith)
    have hnonneg : 0 ≤ (1+z)^((H-1)-1) := Real.rpow_nonneg (by linarith) _
    simp only [g'', shiftedPowerCurvature, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      (abs_nonneg _)
  have hg'0 : g' 0 = H := by simp [g']
  have hfirst (z : ℝ) (hz : z ∈ S) :
      |g' z-H| ≤ shiftedPowerCurvature H * |z| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hderiv x hx).hasDerivWithinAt) hbound
      (convex_Icc _ _ : Convex ℝ S) h0 hz
    simpa only [Real.norm_eq_abs, hg'0, sub_zero] using h
  let f : ℝ → ℝ := fun z => (1+z)^H-H*z
  have hT : uIcc 0 u ⊆ S := uIcc_subset_Icc h0 xu
  have hsecond (z : ℝ) (hz : z ∈ uIcc 0 u) :
      HasDerivWithinAt f (g' z-H) (uIcc 0 u) z := by
    have hl : HasDerivAt (fun q : ℝ => H*q) H z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul H
    exact ((shiftedPow_deriv H z (hT hz)).sub hl).hasDerivWithinAt
  have hsecondBound (z : ℝ) (hz : z ∈ uIcc 0 u) :
      ‖g' z-H‖ ≤ shiftedPowerCurvature H * |u| := by
    have hzabs : |z| ≤ |u| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hz
    rw [Real.norm_eq_abs]
    exact (hfirst z (hT hz)).trans
      (mul_le_mul_of_nonneg_left hzabs (shiftedPowerCurvature_nonneg H))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hsecond hsecondBound
    (convex_uIcc (𝕜:=ℝ) 0 u) left_mem_uIcc right_mem_uIcc
  have hf0 : f 0 = 1 := by simp [f]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hf0, sub_zero] at hh
  have hl : f u-1 = (1+u)^H-1-H*u := by dsimp only [f]; ring
  rw [hl] at hh
  calc
    |(1+u)^H-1-H*u| ≤ shiftedPowerCurvature H * |u| * |u| := hh
    _ = shiftedPowerCurvature H * u^2 := by rw [mul_assoc, ← pow_two, sq_abs]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def radialOffsetSize (v : V) : ℝ := 2*‖v‖ + ‖v‖^2

private def radialOffset (k v : V) : ℝ :=
  (2*⟪k,v⟫_ℝ + ‖v‖^2)/‖k‖^2

private theorem radialOffsetSize_nonneg (v : V) : 0 ≤ radialOffsetSize v := by
  unfold radialOffsetSize
  positivity

private theorem radialOffset_le (k v : V) (hk : 1 ≤ ‖k‖) :
    |radialOffset k v| ≤ radialOffsetSize v / ‖k‖ := by
  have hkp : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one hk
  have hks : 0 < ‖k‖^2 := pow_pos hkp _
  have hv : 0 ≤ ‖v‖^2 := sq_nonneg _
  have hterm : |2*⟪k,v⟫_ℝ| ≤ 2*(‖k‖*‖v‖) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k v) (by norm_num)
  have hlarge : ‖v‖^2 ≤ ‖k‖ * ‖v‖^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hv
  have hdiv : (radialOffsetSize v / ‖k‖)*‖k‖^2 = ‖k‖*radialOffsetSize v := by
    field_simp [hkp.ne'] <;> ring
  rw [radialOffset, abs_div, abs_of_nonneg hks.le, div_le_iff₀ hks, hdiv]
  calc
    |2*⟪k,v⟫_ℝ + ‖v‖^2| ≤ |2*⟪k,v⟫_ℝ| + ‖v‖^2 := by
      let a : ℝ := 2*⟪k,v⟫_ℝ
      let b : ℝ := ‖v‖^(2:ℕ)
      change |a+b| ≤ |a|+b
      have hb : 0 ≤ b := sq_nonneg _
      have habs : |b| = b := abs_of_nonneg hb
      have htri : |a+b| ≤ |a|+|b| := abs_add_le a b
      rw [habs] at htri
      exact htri
    _ ≤ 2*(‖k‖*‖v‖)+‖k‖*‖v‖^2 := add_le_add hterm hlarge
    _ = ‖k‖*radialOffsetSize v := by dsimp only [radialOffsetSize]; ring

private theorem radialOffset_power (H : ℝ) (k v : V) (hk : 0 < ‖k‖)
    (hv : 0 ≤ 1+radialOffset k v) :
    ‖k+v‖^(2*H) = ‖k‖^(2*H)*(1+radialOffset k v)^H := by
  have hsq : ‖k+v‖^2 = ‖k‖^2*(1+radialOffset k v) := by
    rw [norm_add_sq_real]
    dsimp only [radialOffset]
    field_simp [hk.ne'] <;> ring
  calc
    ‖k+v‖^(2*H) = (‖k+v‖^2)^H := by
      rw [Real.rpow_mul (norm_nonneg (k+v)), Real.rpow_two]
    _ = (‖k‖^2*(1+radialOffset k v))^H := congrArg (fun z : ℝ => z^H) hsq
    _ = ‖k‖^(2*H)*(1+radialOffset k v)^H := by
      rw [Real.mul_rpow (sq_nonneg ‖k‖) hv, Real.rpow_mul (norm_nonneg k), Real.rpow_two]

private theorem radialOffset_mixed (k v w : V) (hk : 0 < ‖k‖) :
    radialOffset k v + radialOffset k w - radialOffset k (v+w) =
      (-2*⟪v,w⟫_ℝ)/‖k‖^2 := by
  dsimp only [radialOffset]
  rw [norm_add_sq_real v w, inner_add_right]
  field_simp [hk.ne'] <;> ring

/-- The mixed radial difference has the actual decay rate at infinity. -/
theorem isotropic_radial_mixed_difference_bound (H : ℝ) (hH : H < 1) (v w : V) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ k : V, R ≤ ‖k‖ →
      |‖k+v‖^(2*H) + ‖k+w‖^(2*H) - ‖k+(v+w)‖^(2*H) - ‖k‖^(2*H)| ≤
        C*‖k‖^(2*H-2) := by
  let D : V → ℝ := radialOffsetSize
  let A : ℝ := shiftedPowerCurvature H
  let R : ℝ := 1+2*(D v+D w+D (v+w))
  let C : ℝ := |H*(-2*⟪v,w⟫_ℝ)| + A*(D v^2+D w^2+D (v+w)^2)
  have hA : 0 ≤ A := shiftedPowerCurvature_nonneg H
  have hD (z : V) : 0 ≤ D z := radialOffsetSize_nonneg z
  refine ⟨R, C, ?_, ?_⟩
  · dsimp only [C]
    exact add_nonneg (abs_nonneg _) (mul_nonneg hA (by positivity))
  intro k hk
  let r : ℝ := ‖k‖
  let δ : V → ℝ := radialOffset k
  let e : V → ℝ := fun z => (1+δ z)^H-1-H*δ z
  have hR : 1 ≤ r := by
    change R ≤ r at hk
    dsimp only [R] at hk
    linarith [hD v, hD w, hD (v+w)]
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hR
  have hr2 : 0 < r^2 := pow_pos hr _
  have hsmall (z : V) (hz : z=v ∨ z=w ∨ z=v+w) : |δ z| ≤ 1/2 := by
    have hsum : D z ≤ D v+D w+D (v+w) := by
      rcases hz with hz | hz | hz
      · rw [hz]
        linarith [hD w,hD (v+w)]
      · rw [hz]
        linarith [hD v,hD (v+w)]
      · rw [hz]
        linarith [hD v,hD w]
    refine (radialOffset_le k z hR).trans ((div_le_iff₀ hr).2 ?_)
    change R ≤ r at hk
    dsimp only [R] at hk
    linarith
  have he (z : V) (hz : z=v ∨ z=w ∨ z=v+w) : |e z| ≤ A*D z^2/r^2 := by
    have hloc : |e z| ≤ A*(δ z)^2 := shiftedPower_quadratic_remainder H hH _ (hsmall z hz)
    have hq : (δ z)^2 ≤ (D z/r)^2 := by
      rw [← sq_abs (δ z)]
      exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg (hD z) hr.le)).2 (radialOffset_le k z hR)
    calc
      |e z| ≤ A*(δ z)^2 := hloc
      _ ≤ A*(D z/r)^2 := mul_le_mul_of_nonneg_left hq hA
      _ = A*D z^2/r^2 := by rw [div_pow, mul_div_assoc]
  have hexp (z : V) (hz : z=v ∨ z=w ∨ z=v+w) :
      ‖k+z‖^(2*H) = r^(2*H)*(1+H*δ z+e z) := by
    have harg := (abs_le.mp (hsmall z hz)).1
    rw [radialOffset_power H k z hr (by change 0 ≤ 1+δ z; linarith)]
    change r^(2*H)*(1+δ z)^H = _
    congr 1
    dsimp only [e]
    ring
  have hmix : δ v + δ w - δ (v+w) = (-2*⟪v,w⟫_ℝ)/r^2 :=
    radialOffset_mixed k v w hr
  let L : ℝ := H*(-2*⟪v,w⟫_ℝ)/r^2
  have hlin : H*(δ v+δ w-δ (v+w)) = L := by
    rw [hmix]
    dsimp only [L]
    ring
  have hrepr : ‖k+v‖^(2*H) + ‖k+w‖^(2*H) - ‖k+(v+w)‖^(2*H) - r^(2*H) =
      r^(2*H)*(L+e v+e w-e (v+w)) := by
    rw [hexp v (Or.inl rfl), hexp w (Or.inr (Or.inl rfl)),
      hexp (v+w) (Or.inr (Or.inr rfl)), ← hlin]
    ring
  have hL : |L| = |H*(-2*⟪v,w⟫_ℝ)|/r^2 := by
    dsimp only [L]
    rw [abs_div, abs_of_nonneg hr2.le]
  have hev := he v (Or.inl rfl)
  have hew := he w (Or.inr (Or.inl rfl))
  have hevw := he (v+w) (Or.inr (Or.inr rfl))
  have hsum : |L+e v+e w-e (v+w)| ≤ C/r^2 := by
    rw [abs_le]
    have hc : C/r^2 = |L|+A*D v^2/r^2+A*D w^2/r^2+A*D (v+w)^2/r^2 := by
      rw [hL]
      dsimp only [C]
      ring
    rw [hc]
    have hv' := abs_le.mp hev
    have hw' := abs_le.mp hew
    have hvw' := abs_le.mp hevw
    exact ⟨by linarith [neg_abs_le L, hv'.1, hw'.1, hvw'.2],
      by linarith [le_abs_self L, hv'.2, hw'.2, hvw'.1]⟩
  change |‖k+v‖^(2*H) + ‖k+w‖^(2*H) - ‖k+(v+w)‖^(2*H) - r^(2*H)| ≤ C*r^(2*H-2)
  have hpower : r^(2*H-2) = r^(2*H)/r^2 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_sub_natCast hr.ne' (2*H) 2
  rw [hrepr, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _), hpower]
  calc
    r^(2*H)*|L+e v+e w-e (v+w)| ≤ r^(2*H)*(C/r^2) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hr.le _)
    _ = C*(r^(2*H)/r^2) := by ring

theorem isotropic_radial_mixed_difference_tendsto (H : ℝ) (hH : H < 1) (v w : V) :
    Tendsto (fun k : V =>
      ‖k+v‖^(2*H) + ‖k+w‖^(2*H) - ‖k+(v+w)‖^(2*H) - ‖k‖^(2*H))
      (cobounded V) (𝓝 0) := by
  obtain ⟨R,C,_,hbound⟩ := isotropic_radial_mixed_difference_bound H hH v w
  have hge : ∀ᶠ k : V in cobounded V, R ≤ ‖k‖ :=
    (tendsto_norm_cobounded_atTop (E:=V)).eventually_ge_atTop R
  have hp : Tendsto (fun r : ℝ => r^(2*H-2)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show 0 < -(2*H-2) by linarith)
    simpa only [neg_neg] using h
  have hpr : Tendsto (fun k : V => ‖k‖^(2*H-2)) (cobounded V) (𝓝 0) :=
    hp.comp tendsto_norm_cobounded_atTop
  have hC : Tendsto (fun k : V => C*‖k‖^(2*H-2)) (cobounded V) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul hpr
  refine squeeze_zero_norm' (hge.mono ?_) hC
  intro k hk
  simpa only [Real.norm_eq_abs] using hbound k hk

end
end CriticalRange
