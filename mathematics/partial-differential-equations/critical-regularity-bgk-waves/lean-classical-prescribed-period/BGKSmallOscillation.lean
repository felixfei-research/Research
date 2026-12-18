import BGKLocalChart

noncomputable section
namespace BGKEnergyOrbit
open Set

theorem small_actual_oscillation {H : ℝ → ℝ} {k r₀ : ℝ} (hk : 0<k) (hr₀ : 0<r₀)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    ∃ φ E : ℝ → ℝ, ∃ P>0, (∀ x, |φ x|<r₀) ∧
      (∀ x, HasDerivAt φ (-E x) x) ∧ (∀ x, HasDerivAt E (-H (φ x)) x) ∧
      Function.Periodic φ P ∧ Function.Periodic E P ∧
      (∃ x, E x≠0) ∧ (∀ p>0, Function.Periodic E p → P≤p) := by
  obtain ⟨r,hr,hrr,e,he0,_,J,hJ,hJpos,hder,hrel⟩ := well_chart_core hk hr₀ hc h0 hd
  have hEpos : 0<e r := he0 ▸ e.strictMono hr
  have hEneg : e (-r)<0 := he0 ▸ e.strictMono (neg_neg_of_pos hr)
  let a := min (-e (-r)) (e r)/2
  have ha : 0<a := by exact div_pos (lt_min (neg_pos.mpr hEneg) hEpos) (by norm_num)
  have hh (z : ℝ) (hz : z ∈ Icc (-a) a) : e.symm z ∈ Icc (-r) r := by
    refine ⟨e.le_symm_apply.mpr ?_, e.symm_apply_le.mpr ?_⟩
    · have H := min_le_left (-e (-r)) (e r)
      dsimp [a] at hz
      linarith [hz.1]
    · have H := min_le_right (-e (-r)) (e r)
      dsimp [a] at hz
      linarith [hz.2]
  obtain ⟨z₀,hz₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : -a≤a)) hJ.continuousOn
  obtain ⟨φ,E,P,hP,hrange,hφ,hE,hperφ,hperE,hne,hminP⟩ :=
    conjugate_oscillator ha hk (hJpos z₀) hJ hmin (fun z _ => hder z)
      (e.symm.strictMono.strictMonoOn _) (fun z hz => hrel z (hh z hz))
  refine ⟨φ,E,P,hP,?_ ,hφ,hE,hperφ,hperE,hne,hminP⟩
  intro x
  obtain ⟨z,hz,heq⟩ := hrange x
  rw [←heq]
  exact (abs_le.mpr (hh z hz)).trans_lt hrr
end BGKEnergyOrbit
