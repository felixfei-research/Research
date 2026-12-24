import IwaniecActualProjectedCapVariation
import HodgeContact

/-! Literal contact pairings for the closed actual L² constraint.
The two signed projected test memberships are proved from the pointwise
cap and weak derivative of the chosen cutoff, not posited. The actual
mollifier/test descent to the torus and final density/locality still need
their own construction. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
variable {Q U E T G : Type*} [MeasurableSpace Q] [MeasurableSpace G]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (μ : Measure Q)

theorem literal_contact_from_actual_projected_cutoff
    (W : T→H2 μ U) (V : T→H2 μ E) (a₀ : H2 μ E) (R ε : ℝ)
    (η ζ : H2 μ U) (hη : weakGaugePi μ W η=η)
    (hζ : ζ∈weakRadiusConstraint μ W V a₀ R)
    (hmin : ‖η-ζ‖=⨅ v : weakRadiusConstraint μ W V a₀ R,‖η-(v:H2 μ U)‖)
    (ν : ℕ→Measure G) [∀ n,IsProbabilityMeasure (ν n)]
    (inv : G≃ᵐ G) (even : ∀ n,MeasurePreserving inv (ν n) (ν n))
    (TShift : G→H2 μ U≃ₗᵢ[ℝ] H2 μ U)
    (hInv : ∀ g,TShift (inv g)=(TShift g).symm)
    (scale : ℕ→ℝ) (ht : ∀ n,0<scale n) (ht0 : Tendsto scale atTop (𝓝 0))
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0<c)
    (hζint : ∀ n,Integrable (fun g=>TShift g ζ) (ν n))
    (hH : ∀ n,∀ᵐ g ∂ν n,‖TShift g (η-ζ)-(η-ζ)‖≤a*scale n)
    (hZ : ∀ n,∀ᵐ g ∂ν n,‖TShift g ζ-ζ‖≤b*scale n)
    (q : ℕ→H2 μ U) (q0 : H2 μ U)
    (hq : Tendsto (fun n=>⟪η-ζ,q n⟫) atTop (𝓝 ⟪η-ζ,q0⟫))
    (z w : ℕ→H2 μ E)
    (hAvgFix : ∀ n,weakGaugePi μ W (∫ g,TShift g ζ ∂ν n)=∫ g,TShift g ζ ∂ν n)
    (hAvgCap : ∀ n,z n∈pointRadius μ R)
    (hAvgD : ∀ n φ,⟪V φ,z n⟫=⟪V φ,a₀⟫+⟪W φ,(∫ g,TShift g ζ ∂ν n)⟫)
    (hCutD : ∀ n φ,⟪V φ,w n⟫=⟪W φ,(c*scale n) • q n⟫)
    (hCutCap : ∀ n,∀ᵐ x ∂μ,‖w n x‖≤ε)
    (hCutSupp : ∀ n,∀ᵐ x ∂μ,w n x≠0→‖z n x‖≤R-ε) :
    ⟪η-ζ,q0⟫=0 := by
  have hFixζ : weakGaugePi μ W ζ=ζ := hζ.1
  have hFix : weakGaugePi μ W (η-ζ)=η-ζ := by rw [map_sub,hη,hFixζ]
  have hPair (n : ℕ) :=
    literal_projected_two_sign_admissibility μ W V a₀ R ε (∫ g,TShift g ζ ∂ν n) ((c*scale n) • q n)
      (z n) (w n) (hAvgFix n) (hAvgCap n) (hAvgD n) (hCutD n) (hCutCap n) (hCutSupp n)
  have hPlus (n : ℕ) : (∫ g,TShift g ζ ∂ν n)+(c*scale n) • weakGaugePi μ W (q n)∈weakRadiusConstraint μ W V a₀ R := by
    simpa only [map_smul] using (hPair n).1
  have hMinus (n : ℕ) : (∫ g,TShift g ζ ∂ν n)-(c*scale n) • weakGaugePi μ W (q n)∈weakRadiusConstraint μ W V a₀ R := by
    simpa only [map_smul] using (hPair n).2
  exact HodgeContact.contact_from_even_projected_tests
    (weakRadiusConstraint μ W V a₀ R) (literal_convex_weak_constraint μ W V a₀ R)
    η ζ hζ hmin (weakGaugePi μ W).toLinearMap (weakGaugePi_selfadjoint μ W) hFix
    ν inv even TShift hInv scale ht ht0 a b c ha hb hc hζint hH hZ q q0 hq hPlus hMinus

#print axioms IwaniecMartin.literal_contact_from_actual_projected_cutoff
end IwaniecMartin
