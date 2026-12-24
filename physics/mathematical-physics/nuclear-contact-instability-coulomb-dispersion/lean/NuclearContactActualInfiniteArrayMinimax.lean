import NuclearContactActualFrequencyCalibration
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- The literal noisy inverse endpoint. The data vector runs over every order
and every oriented target with no finite truncation. Convergence of contact
through the united atom is the physical upstream input, not a premise about
the performance of any estimator. -/
namespace NuclearContactDispersion
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

abbrev TargetOrientation := {u : Coordinate // ‖u‖=1}
abbrev DispersionArray := ℕ → TargetOrientation → ℝ
abbrev positiveSmallSeparation : Filter ℝ := 𝓝[>] (0:ℝ)

def actualTargetArray (t : (m : ℕ) → Fin (m+2) → ℝ) (H : HydrogenReferenceSpectrum)
    (B : ℝ → TargetOrientation → ℝ → ResponseTensor) (d : ℝ) : DispersionArray :=
  fun m u => actualConnectedCoefficient m (t m) H (B d u)

def actualReferenceNoiseAtMost (ε : ℝ) (t : (m : ℕ) → Fin (m+2) → ℝ)
    (H : HydrogenReferenceSpectrum) (observed truth : DispersionArray) : Prop :=
  ∀ m u, |observed m u-truth m u|/|actualReferenceCoefficient m (t m) H| ≤ ε

theorem actual_midpoint_admissible_both {ε : ℝ}
    (t : (m : ℕ) → Fin (m+2) → ℝ) (ht : ∀ m, Function.Injective (t m))
    (H : HydrogenReferenceSpectrum) (A B : DispersionArray)
    (h : actualReferenceNoiseAtMost (2*ε) t H A B) :
    let M : DispersionArray := fun m u => (A m u+B m u)/2
    actualReferenceNoiseAtMost ε t H M A ∧ actualReferenceNoiseAtMost ε t H M B := by
  let M : DispersionArray := fun m u => (A m u+B m u)/2
  change actualReferenceNoiseAtMost ε t H M A ∧ actualReferenceNoiseAtMost ε t H M B
  have hR (m : ℕ) : 0 < |actualReferenceCoefficient m (t m) H| :=
    abs_pos.2 (actual_reference_coefficient_ne_zero m (t m) (ht m) H)
  constructor
  · intro m u
    have hA := (div_le_iff₀ (hR m)).1 (h m u)
    apply (div_le_iff₀ (hR m)).2
    rw [show M m u-A m u = (B m u-A m u)/2 by unfold M; ring,
      abs_div,abs_sub_comm (B m u) (A m u),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hA]
  · intro m u
    have hA := (div_le_iff₀ (hR m)).1 (h m u)
    apply (div_le_iff₀ (hR m)).2
    rw [show M m u-B m u = (A m u-B m u)/2 by unfold M; ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hA]

theorem actual_nuclear_contact_minimax_lower
    (t : (m : ℕ) → Fin (m+2) → ℝ) (ht : ∀ m, Function.Injective (t m))
    (H : HydrogenReferenceSpectrum)
    (B : ℝ → TargetOrientation → ℝ → ResponseTensor)
    (Q : ℝ → ℝ) {ρ dstar C : ℝ} (hρ : 0 < ρ) (hstar : 0 < dstar)
    (hQ0 : Q 0 = 4*ρ)
    (hCoalescence : Tendsto Q positiveSmallSeparation (𝓝 (2*ρ)))
    (hMeas : ∀ d ∈ Ico (0:ℝ) dstar, ∀ m u,
      AEMeasurable (fun ω => actualCollinearTrace (m+2) (B d u ω)) positiveFrequencies)
    (hBound : ∀ d ∈ Ico (0:ℝ) dstar, ∀ u, ∃ L : ℝ,
      ∀ᵐ ω ∂positiveFrequencies, ‖B d u ω‖ ≤ L*H.a ω)
    (hContinuity : ∀ d ∈ Ioo (0:ℝ) dstar, ∀ u,
      ∀ᵐ ω ∂positiveFrequencies, ‖B d u ω-B 0 u ω‖ ≤ (C*Real.sqrt d)*H.a ω)
    (estimator : DispersionArray → ℝ) {ε L : ℝ} (hε : 0 < ε) (hL : L < ρ) :
    ∃ d ∈ Ico (0:ℝ) dstar, ∃ observed : DispersionArray,
      actualReferenceNoiseAtMost ε t H observed (actualTargetArray t H B d) ∧
      L < |estimator observed-Q d| := by
  have hs : Tendsto (fun d : ℝ => (5/3:ℝ)*(C*Real.sqrt d)) positiveSmallSeparation (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => (5/3:ℝ)*(C*Real.sqrt d)) := by fun_prop
    simpa only [Real.sqrt_zero,mul_zero] using
      (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : positiveSmallSeparation ≤ 𝓝 (0:ℝ)))
  have hdPos : ∀ᶠ d : ℝ in positiveSmallSeparation, 0 < d := self_mem_nhdsWithin
  have hdUpper : ∀ᶠ d : ℝ in positiveSmallSeparation, d < dstar :=
    (nhdsWithin_le_nhds : positiveSmallSeparation ≤ 𝓝 (0:ℝ)) (gt_mem_nhds hstar)
  have hclose := hs.eventually (gt_mem_nhds (show (0:ℝ)<2*ε by linarith))
  have hQclose := hCoalescence.eventually (gt_mem_nhds (show 2*ρ<4*ρ-2*L by linarith))
  obtain ⟨d,hd,hdS,hE,hQL⟩ := (hdPos.and (hdUpper.and (hclose.and hQclose))).exists
  have hdIn : d ∈ Ico (0:ℝ) dstar := ⟨hd.le,hdS⟩
  have hdOpen : d ∈ Ioo (0:ℝ) dstar := ⟨hd,hdS⟩
  have h0In : (0:ℝ) ∈ Ico (0:ℝ) dstar := ⟨le_rfl,hstar⟩
  let A := actualTargetArray t H B d
  let A₀ := actualTargetArray t H B 0
  have hData : actualReferenceNoiseAtMost (2*ε) t H A A₀ := by
    intro m u
    obtain ⟨Ld,hLd⟩ := hBound d hdIn u
    obtain ⟨L₀,hL₀⟩ := hBound 0 h0In u
    exact (actual_reference_normalized_coefficient_difference m (t m) (ht m) H
      (hMeas d hdIn m u) (hMeas 0 h0In m u) hLd hL₀ (hContinuity d hdOpen u)).trans hE.le
  let M : DispersionArray := fun m u => (A m u+A₀ m u)/2
  have hm := actual_midpoint_admissible_both t ht H A A₀ hData
  change actualReferenceNoiseAtMost ε t H M A ∧ actualReferenceNoiseAtMost ε t H M A₀ at hm
  have hGap : 2*L < Q 0-Q d := by rw [hQ0]; linarith only [hQL]
  by_cases hErr₀ : L < |estimator M-Q 0|
  · exact ⟨0,h0In,M,hm.2,hErr₀⟩
  · have hErrd : L < |estimator M-Q d| := by
      by_contra! hErrd
      have hAbs := abs_sub_le (Q 0) (estimator M) (Q d)
      rw [abs_sub_comm (Q 0) (estimator M)] at hAbs
      have hPos := le_abs_self (Q 0-Q d)
      linarith only [hAbs,hPos,hGap,le_of_not_gt hErr₀,hErrd]
    exact ⟨d,hdIn,M,hm.1,hErrd⟩

end
end NuclearContactDispersion

#print axioms NuclearContactDispersion.actual_midpoint_admissible_both
#print axioms NuclearContactDispersion.actual_nuclear_contact_minimax_lower
