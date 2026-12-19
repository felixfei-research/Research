import QuantumDotNestedDisks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open MeasureTheory Metric Filter Set Topology

noncomputable section
namespace QuantumDotRigidity

/-- Fixed physical graph-form trials across the scalar boundary parameter,
with nonzero volume norms and the attained Rayleigh infimum. -/
structure ScalarGraphCurve (Ω : Set ℂ) where
  Trial : Type
  boundary : Measure ℂ
  field : Trial → ℂ → ℂ
  dbar : Trial → ℂ → ℂ
  trace : Trial → ℂ → ℂ
  volume_pos : ∀ u, 0 < ∫ z in Ω, ‖field u z‖^2
  bottom : ℝ → ℝ
  minimal : ∀ a, 0<a → ∀ u,
    bottom a ≤ (4*(∫ z in Ω, ‖dbar u z‖^2) + a*(∫ z, ‖trace u z‖^2 ∂boundary)) /
      (∫ z in Ω, ‖field u z‖^2)
  attained : ∀ a, 0<a → ∃ u,
    bottom a = (4*(∫ z in Ω, ‖dbar u z‖^2) + a*(∫ z, ‖trace u z‖^2 ∂boundary)) /
      (∫ z in Ω, ‖field u z‖^2)

theorem bottom_ratio_antitone {Ω : Set ℂ} (S : ScalarGraphCurve Ω)
    (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    S.bottom b / b ≤ S.bottom a / a := by
  have hb : 0<b := ha.trans_le hab
  obtain ⟨u,hu⟩ := S.attained a ha
  have hvol := S.volume_pos u
  let K := 4*(∫ z in Ω, ‖S.dbar u z‖^2)
  let B := ∫ z, ‖S.trace u z‖^2 ∂S.boundary
  let V := ∫ z in Ω, ‖S.field u z‖^2
  change S.bottom a = (K+a*B)/V at hu
  have hv : 0<V := hvol
  have hk : 0≤K := mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))
  have hm : S.bottom b ≤ (K+b*B)/V := S.minimal b hb u
  calc
    _ ≤ ((K+b*B)/V)/b := div_le_div_of_nonneg_right hm hb.le
    _ = (K/b+B)/V := by field_simp [hv.ne',hb.ne']
    _ ≤ (K/a+B)/V := by
      apply div_le_div_of_nonneg_right _ hv.le
      gcongr
    _ = ((K+a*B)/V)/a := by field_simp [hv.ne',ha.ne']
    _ = _ := by rw [← hu]

def boundarySlope (θ : ℝ) : ℝ := (1-Real.sin θ)/Real.cos θ

def scalarParameter (θ m l : ℝ) : ℝ := (l+m)*boundarySlope θ

theorem slope_pos (θ : ℝ) (h₁ : -(Real.pi/2)<θ) (h₂ : θ<Real.pi/2) :
    0 < boundarySlope θ := by
  have hp := Real.cos_pos_of_mem_Ioo ⟨h₁,h₂⟩
  have hs : Real.sin θ < 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    have hc : 0<(Real.cos θ)^2 := by positivity
    have H := Real.sin_le_one θ
    rcases H.lt_or_eq with h'|h'
    · exact h'
    · rw [h'] at h
      nlinarith
  exact div_pos (sub_pos.mpr hs) hp

/-- The first-branch identification of Duran--Mas--Sanz-Perela, Prop. 3.2,
and the positive spectral branch of Lemma 3.1, not a shape inequality. -/
structure DiracFirstBranch {Ω : Set ℂ} (S : ScalarGraphCurve Ω) where
  first : ℝ → ℝ → ℝ
  aboveMass : ∀ θ m, -(Real.pi/2)<θ → θ<Real.pi/2 → 0≤m → m < first θ m
  scalarIdentification : ∀ θ m, -(Real.pi/2)<θ → θ<Real.pi/2 → 0≤m →
    S.bottom (scalarParameter θ m (first θ m)) = (first θ m)^2-m^2

theorem dirac_comparison_with_equal_area_scalar {Ω D : Set ℂ}
    (S : ScalarGraphCurve Ω) (T : ScalarGraphCurve D)
    (L : DiracFirstBranch S) (LD : DiracFirstBranch T)
    (hcompare : ∀ a, 0<a → T.bottom a ≤ S.bottom a)
    {θ m : ℝ} (h₁ : -(Real.pi/2)<θ) (h₂ : θ<Real.pi/2) (hm : 0≤m) :
    LD.first θ m ≤ L.first θ m ∧
    (LD.first θ m = L.first θ m →
      T.bottom (scalarParameter θ m (LD.first θ m)) =
        S.bottom (scalarParameter θ m (LD.first θ m))) := by
  have ht := slope_pos θ h₁ h₂
  let k := boundarySlope θ
  let x := L.first θ m
  let y := LD.first θ m
  let a := scalarParameter θ m x
  let b := scalarParameter θ m y
  have hx : m<x := L.aboveMass θ m h₁ h₂ hm
  have hy : m<y := LD.aboveMass θ m h₁ h₂ hm
  have hxa : 0<x+m := by linarith
  have hyb : 0<y+m := by linarith
  have ha : 0<a := mul_pos hxa ht
  have hb : 0<b := mul_pos hyb ht
  have hs : S.bottom a = x^2-m^2 := L.scalarIdentification θ m h₁ h₂ hm
  have hD : T.bottom b = y^2-m^2 := LD.scalarIdentification θ m h₁ h₂ hm
  have hs' : S.bottom a/a=(x-m)/k := by
    rw [hs]
    change (x^2-m^2)/((x+m)*k) = _
    field_simp [hxa.ne',ht.ne']
    ring
  have hD' : T.bottom b/b=(y-m)/k := by
    rw [hD]
    change (y^2-m^2)/((y+m)*k) = _
    field_simp [hyb.ne',ht.ne']
    ring
  constructor
  · change y≤x
    by_contra! h
    have hab : a≤b := mul_le_mul_of_nonneg_right (add_le_add_right h.le _) ht.le
    have hh := (div_le_div_of_nonneg_right (hcompare b hb) hb.le).trans
      (bottom_ratio_antitone S a b ha hab)
    rw [hD',hs'] at hh
    exact (not_lt_of_ge hh) (div_lt_div_of_pos_right (sub_lt_sub_right h _) ht)
  · intro h
    change y=x at h
    have hab : a=b := congrArg (scalarParameter θ m) h.symm
    change T.bottom b = S.bottom b
    rw [hD, ← hab, hs, h]

#print axioms dirac_comparison_with_equal_area_scalar
end QuantumDotRigidity
