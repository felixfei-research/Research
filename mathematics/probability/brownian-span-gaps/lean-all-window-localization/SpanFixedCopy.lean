import SpanGlobalFromFixed
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace BrownianSpanGlobal
open BrownianSpan

def levelHit (G : ℝ → ℝ → ℝ) (C h : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=h ∧ G u v=C

structure FixedMicroscopicCopy (G : ℝ → ℝ → ℝ) (C H T δ : ℝ) where
  F : ℝ → ℝ
  A : ℝ
  B : ℝ
  lo : ℝ
  hi : ℝ
  left : ℝ
  right : ℝ
  c : ℝ
  μ : Measure ℝ
  μfinite : IsFiniteMeasure μ
  hF : Continuous F
  hA : A ≠ 0
  hlo : lo < left
  hhi : right < hi
  hc : 0<c
  hChart : ∀ s ∈ Ioo lo hi, affineLag A B s ∈ Icc 0 H ∧
    |affineLag A B s - T| < δ ∧ (levelHit G C (affineLag A B s) ↔ 0 ≤ F s)
  hHolder : ∀ α : ℝ,0<α → α<1/2 → ∃ K≥0,∀ x y,|F x-F y|≤K*|x-y|^α
  hMass : 0<μ univ
  hLevel : ∀ᵐ z ∂μ,z∈Icc left right ∧ F z=0
  hEnergy : ∀ β : ℝ,0<β → β<1/2 → (∫⁻ z,levelPotential μ β z ∂μ)≠⊤
  hOsc : ∀ q : ℚ,0<q → ∀ᵐ z ∂μ,∀ᶠ n in atTop,∀ pos,oscillatesAt F c (q:ℝ) pos n z

/-- This is the precise fixed-window input from Sections 2–4. It does not
refer to spans, cut extrema, or global components. -/
def SuppliesFixedCopies (G : ℝ → ℝ → ℝ) (C H : ℝ) : Prop :=
  ∀ T ∈ Ioo 0 H, IsLeast (Icc 0 H ∩ {h | levelHit G C h}) T →
    ∀ δ > 0, Nonempty (FixedMicroscopicCopy G C H T δ)

def statedLocalLower (W : ℝ → ℝ) (a b : ℝ) : Prop :=
  (1/2:ℝ≥0∞)≤dimH (realLagBoundary W ∩ Ioo a b) ∧
    ∀ η : ℝ,η<1/2 → ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ pos,
      η≤Real.log (Nat.card (PrintedLocalComponents W pos ε a b):ℝ)/Real.log (1/ε)

theorem transfer_actual_microscopic_copy {W : ℝ → ℝ} (hW : Continuous W)
    {G : ℝ → ℝ → ℝ} {C H T δ a b sign t₀ : ℝ}
    (hSign : sign=1 ∨ sign= -1) (D : FixedMicroscopicCopy G C H T δ)
    (hTransfer : ∀ h ∈ Icc 0 H, |h-T| < δ →
      (sign*h+t₀ ∈ spans W ↔ levelHit G C h))
    (hNear : ∀ h, |h-T| < δ → sign*h+t₀ ∈ Ioo a b ∩ timeUnit) :
    statedLocalLower W a b := by
  letI := D.μfinite
  have hn (s : ℝ) := hNear (affineLag D.A D.B s)
  have ha (s : ℝ) : affineLag (sign*D.A) (sign*D.B+t₀) s =
      sign*affineLag D.A D.B s+t₀ := by unfold affineLag; ring
  let P : SignLagWindow W D.F (sign*D.A) (sign*D.B+t₀) D.lo D.hi a b :=
    { slope := mul_ne_zero (by rcases hSign with h|h <;> simp [h]) D.hA
      chartUnit := fun s hs => ha s ▸ (hn s (D.hChart s hs).2.1).2
      chartInside := fun s hs => ha s ▸ (hn s (D.hChart s hs).2.1).1
      chartSigns := by
        intro s hs
        exact span_subtype_iff.trans (by
          change affineLag (sign*D.A) (sign*D.B+t₀) s ∈ spans W ↔ 0≤D.F s
          rw [ha]
          exact (hTransfer _ (D.hChart s hs).1 (D.hChart s hs).2.1).trans (D.hChart s hs).2.2) }
  exact printed_lower_count_eventual hW.continuousOn P D.hF D.hlo D.hhi D.hc
    D.hHolder D.μ D.hMass D.hLevel D.hEnergy D.hOsc

end BrownianSpanGlobal
