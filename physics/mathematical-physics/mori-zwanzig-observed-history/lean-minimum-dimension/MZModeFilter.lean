import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open MeasureTheory Set
namespace MZMemory

noncomputable def phase (w t : ℝ) : ℂ := Complex.exp ((w*t : ℝ)*Complex.I)

theorem phase_add (w s t : ℝ) : phase w (s+t) = phase w s * phase w t := by
  unfold phase
  rw [←Complex.exp_add]
  push_cast
  ring_nf

theorem phase_norm (w t : ℝ) : ‖phase w t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_ne_zero (w t : ℝ) : phase w t ≠ 0 := Complex.exp_ne_zero _

theorem phase_separate (w x : ℝ) (h : w ≠ x) :
    ∃ s : ℝ, 0≤s ∧ phase w s ≠ phase x s := by
  let s := Real.pi / |w-x|
  have hs : 0<s := div_pos Real.pi_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  refine ⟨s,hs.le,?_⟩
  have hd : phase w s = phase (w-x) s * phase x s := by
    unfold phase
    rw [← Complex.exp_add]; push_cast; ring_nf
  have hp : phase (w-x) s = -1 := by
    by_cases hc : 0≤w-x
    · have he : (w-x)*s=Real.pi := by
        dsimp [s]; rw [abs_of_nonneg hc]; field_simp [sub_ne_zero.mpr h]
      simpa only [phase,he] using Complex.exp_pi_mul_I
    · have he : (w-x)*s= -Real.pi := by
        dsimp [s]; rw [abs_of_neg (lt_of_not_ge hc)]; field_simp [sub_ne_zero.mpr h]
        <;> ring
      rw [phase,he,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
      norm_num
  rw [hd,hp,neg_one_mul]
  intro hh
  exact phase_ne_zero x s (by linear_combination -(1/2 : ℂ)*hh)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev TailL1 (f : ℝ → E) : Prop := IntegrableOn f (Ioi (0:ℝ))

theorem tailShift {f : ℝ → E} (hf : TailL1 f) {s : ℝ} (hs : 0≤s) :
    TailL1 (fun t => f (t+s)) := by
  have hfs := hf.mono_set (Ioi_subset_Ioi hs)
  have hm := (measurePreserving_add_right (volume : Measure ℝ) s).integrableOn_comp_preimage
    (Homeomorph.addRight s).isClosedEmbedding.measurableEmbedding (f := f) (s := Ioi s)
  have he : (fun t : ℝ => t+s) ⁻¹' Ioi s = Ioi 0 := by
    ext t
    simp only [mem_preimage,mem_Ioi]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [he] at hm
  exact hm.mpr hfs

theorem single_mode_integrable_only_zero (w : ℝ) (x : E)
    (h : TailL1 (fun t => phase w t • x)) : x = 0 := by
  have hg := h.norm
  simp only [norm_smul,phase_norm,one_mul] at hg
  rcases (integrableOn_const_iff (C := ‖x‖) (μ := volume) (s := Ioi (0:ℝ))).mp hg with h0 | hf
  · simpa using h0
  · rw [Real.volume_Ioi] at hf
    contradiction

theorem diff_modes {J : Type*} (S : Finset J) (freq : J → ℝ) (a : J → E) (s : ℝ) (z : ℂ) (t : ℝ) :
    (∑ k ∈ S,phase (freq k) (t+s) • a k) - z • (∑ k ∈ S, phase (freq k) t • a k) =
      ∑ k ∈ S, phase (freq k) t • ((phase (freq k) s-z) • a k) := by
  rw [Finset.smul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [phase_add,mul_smul,sub_smul,smul_sub,smul_comm z]

/-- A finite sum of distinct unit-frequency oscillations is integrable on a
half-line only if all amplitudes vanish. No limiting/residue assertion is used. -/
theorem modal_integrable_unique {J : Type*} [DecidableEq J] (S : Finset J)
    (freq : J → ℝ) (hinj : Function.Injective freq) (a : J → E) (j : J)
    (hj : j ∈ S) (hL : TailL1 (fun t => ∑ k ∈ S, phase (freq k) t • a k)) :
    a j = 0 := by
  classical
  induction S using Finset.strongInduction generalizing a with
  | H S ih =>
    by_cases eq : S = {j}
    · subst S
      simp only [Finset.sum_singleton] at hL
      exact single_mode_integrable_only_zero _ _ hL
    · have hex : ∃ k ∈ S, k ≠ j := by
        by_contra! hn
        exact eq (Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,hn⟩)
      obtain ⟨k,hk,hkj⟩ := hex
      obtain ⟨s,hs,hsep⟩ := phase_separate (freq j) (freq k) (fun h => Ne.symm hkj (hinj h))
      let z := phase (freq k) s
      let b (l : J) := (phase (freq l) s-z) • a l
      have hd := (tailShift hL hs).sub (Integrable.fun_smul z hL)
      change TailL1 (fun t => (∑ l ∈ S, phase (freq l) (t+s) • a l) - z • (∑ l ∈ S, phase (freq l) t • a l)) at hd
      simp_rw [diff_modes] at hd
      have heq : (fun t => ∑ l ∈ S, phase (freq l) t • b l) =
          (fun t => ∑ l ∈ S.erase k, phase (freq l) t • b l) := by
        funext t
        rw [← Finset.sum_erase_add _ _ hk]
        simp [b,z]
      have hd' : TailL1 (fun t => ∑ l ∈ S.erase k, phase (freq l) t • b l) := by
        rw [← heq]
        exact hd
      have hh := ih (S.erase k) (Finset.erase_ssubset hk) b
        (Finset.mem_erase.mpr ⟨Ne.symm hkj,hj⟩) hd'
      exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hsep)

end MZMemory
