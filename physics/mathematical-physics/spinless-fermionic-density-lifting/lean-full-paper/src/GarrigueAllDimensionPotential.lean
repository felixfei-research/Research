import GarriguePotentialLineChart

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]
local notation "E" => (Fin (d+1)→ℝ)

def OriginalPotentialExponent (d:ℕ) (p:ℝ) : Prop :=
  if d=0 then p=1 else if d=1 then 1<p else p=(d+1:ℕ)/2

theorem positivePotential_Lp_smoothBound (p:ℝ) (hp:OriginalPotentialExponent d p)
    (w:E→ℝ≥0∞) (hw:Measurable w) (hm:(∫⁻ x,w x^p)≠⊤) :
    ∃ C:ℝ≥0∞, C≠⊤ ∧ SmoothPotentialBound (H:=H) volume w C := by
  rcases d with _|d
  · have hp1 : p=1 := by simpa [OriginalPotentialExponent] using hp
    rw [hp1] at hm
    simp only [ENNReal.rpow_one] at hm
    exact smoothPotentialBound_fin_one w hw hm
  rcases d with _|d
  · have hp1 : 1<p := by simpa [OriginalPotentialExponent] using hp
    have hd : Module.finrank ℝ (Fin 2→ℝ)=2 := by simp
    exact potential_bound_plane volume hd p hp1 w hw.aemeasurable hm
  · have hp1 : p=((d+2+1:ℕ):ℝ)/2 := by simpa [OriginalPotentialExponent,Nat.succ_eq_add_one,add_assoc] using hp
    have hd : 2 < Module.finrank ℝ (Fin (d+2+1)→ℝ) := by simp
    have hq : p=(Module.finrank ℝ (Fin (d+2+1)→ℝ):ℝ)/2 := by rw [hp1]; simp
    rw [hq] at hm
    exact potential_bound_critical volume hd w hw.aemeasurable hm

theorem potential_smoothBound_Lp_plus_Linf
    (p:ℝ) (hp:OriginalPotentialExponent d p)
    (w g:E→ℝ≥0∞) (hw:Measurable w) (hg:Measurable g)
    (hLp:(∫⁻ x,g x^p)≠⊤) (B:ℝ≥0∞) (hB:B≠⊤)
    (hSum:∀ᵐ x ∂volume,w x ≤ g x+B) :
    ∃ C:ℝ≥0∞, C≠⊤ ∧ SmoothPotentialBound (H:=H) volume w C := by
  obtain ⟨A,hA,hS⟩ := positivePotential_Lp_smoothBound (H:=H) p hp g hg hLp
  refine ⟨A+B,ENNReal.add_ne_top.mpr ⟨hA,hB⟩,?_⟩
  intro u hu hc
  have h := hS u hu hc
  have hU : Measurable (fun x:E=>‖u x‖ₑ^(2:ℝ)) := hu.continuous.enorm.measurable.pow_const _
  calc
    _ ≤ ∫⁻ x,(g x+B)*‖u x‖ₑ^(2:ℝ) := lintegral_mono_ae (hSum.mono fun x hx=>mul_le_mul_right' hx _)
    _ = (∫⁻ x,g x*‖u x‖ₑ^(2:ℝ)) + B*(∫⁻ x,‖u x‖ₑ^(2:ℝ)) := by
      simp_rw [add_mul]
      rw [lintegral_add_left (hg.mul hU),lintegral_const_mul'' _ hU.aemeasurable]
    _ ≤ A*((∫⁻ x,‖u x‖ₑ^(2:ℝ))+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))) +
        B*((∫⁻ x,‖u x‖ₑ^(2:ℝ))+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))) :=
      add_le_add h (mul_le_mul_left' le_self_add _)
    _ = _ := by ring

#print axioms positivePotential_Lp_smoothBound
#print axioms potential_smoothBound_Lp_plus_Linf
end GarrigueFull
