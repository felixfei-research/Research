import RKActualODERegularity
open Filter Set
open scoped Topology
namespace RKFullPaper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_solution_smooth (f : ℝ × E → E) (y : ℝ → E) (t : ℝ) (m : ℕ)
    (hf : ContDiffAt ℝ m f (t,y t))
    (hODE : ∀ᶠ s in 𝓝 t, HasDerivAt y (f (s,y s)) s) : ContDiffAt ℝ m y t := by
  obtain ⟨a, ha, hfa⟩ := hf.contDiffOn (m := m) le_rfl (by simp)
  have hy : ContinuousAt y t := (mem_of_mem_nhds hODE).continuousAt
  have hp : ContinuousAt (fun x : ℝ => (x,y x)) t := continuousAt_id.prodMk hy
  have hb : ∀ᶠ x in 𝓝 t, (x,y x) ∈ a := hp ha
  obtain ⟨s, hsub, ho, ht⟩ := mem_nhds_iff.mp (hODE.and hb)
  have hMap : MapsTo (fun x : ℝ => (x,y x)) s a := fun x hx => (hsub hx).2
  have hd : DifferentiableOn ℝ y s := fun x hx => (hsub hx).1.differentiableAt.differentiableWithinAt
  have recu (n : ℕ) (hn : n ≤ m) : ContDiffOn ℝ n y s := by
    induction n with
    | zero => exact contDiffOn_zero.mpr hd.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen ho]
      refine ⟨hd, by simp, ?_⟩
      have h := (hfa.of_le (by exact_mod_cast (Nat.le_of_succ_le hn))).comp (contDiff_id.contDiffOn.prodMk (ih (Nat.le_of_succ_le hn))) hMap
      apply h.congr
      intro x hx
      exact (hsub hx).1.deriv
  exact (recu m le_rfl t ht).contDiffAt (ho.mem_nhds ht)

end RKFullPaper
#print axioms RKFullPaper.local_solution_smooth
