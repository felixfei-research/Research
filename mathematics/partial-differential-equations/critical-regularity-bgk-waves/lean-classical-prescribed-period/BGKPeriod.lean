import BGKClock

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Set

theorem cosine_clock_minimal {u : ℝ → ℝ} (hu : Continuous u) (huper : Function.Periodic u (2*Real.pi))
    (e : ℝ ≃o ℝ) (he : ∀ x,e x=clock u x) :
    let P := clock u (2*Real.pi)
    let F := fun x => Real.cos (e.symm x)
    0<P ∧ Function.Periodic F P ∧ ∀ p>0, Function.Periodic F p → P≤p := by
  have he0 : e 0=0 := by rw [he]; simp [clock]
  have hei0 : e.symm 0=0 := by simpa only [he0] using e.symm_apply_apply (0:ℝ)
  let P := clock u (2*Real.pi)
  have hp : 0<P := by
    change 0 < clock u (2*Real.pi)
    rw [← he,← he0]
    exact e.strictMono (by linarith [Real.pi_pos])
  have hshift (x : ℝ) : e.symm (x+P)=e.symm x+2*Real.pi := by
    apply e.injective
    rw [e.apply_symm_apply,he,clock_shift hu huper,←he,e.apply_symm_apply]
  refine ⟨hp,?_ ,?_⟩
  · intro x
    dsimp only
    rw [hshift,Real.cos_add_two_pi]
  · intro p hpp hper
    have H : Real.cos (e.symm p)=1 := by
      have J := hper 0
      simpa [hei0] using J
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp H
    have hm0 : (0:ℝ) < m*(2*Real.pi) := by
      rw [hm,← hei0]
      exact e.symm.strictMono hpp
    have hm1 : (1:ℝ)≤m := by
      have H' : (0:ℝ)<m := (mul_pos_iff_of_pos_right (by positivity : (0:ℝ)<2*Real.pi)).mp hm0
      have HM : (0:ℤ)<m := by exact_mod_cast H'
      exact_mod_cast (show (1:ℤ)≤m by omega)
    change clock u (2*Real.pi) ≤ p
    rw [←he,←e.apply_symm_apply p,←hm]
    exact e.monotone (by nlinarith [Real.pi_pos])

end BGKEnergyOrbit
