import VBIsoStep
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

theorem vb_iso_grid_cost (f : SmoothLift) {C D : ℝ} (hC : 0<C) (hD : 0≤D)
    (hstep : ∀ t δ (ht : t∈Icc (0:ℝ) 1) (hδ : t+δ∈Icc (0:ℝ) 1), 0≤δ → δ≤C →
      smoothBaseDistance (1/2) (vbIsoLift f t ht) (vbIsoLift f (t+δ) hδ) ≤ ENNReal.ofReal (D*δ^2))
    (N : ℕ) (hN : 0<N) (hNC : (N:ℝ)⁻¹≤C) :
    smoothBaseDistance (1/2) SmoothLift.idLift f≤ENNReal.ofReal (D/(N:ℝ)) := by
  let δ : ℝ := (N:ℝ)⁻¹
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hδ : 0<δ := inv_pos.mpr hNp
  have hδN : (N:ℝ)*δ=1 := mul_inv_cancel₀ hNp.ne'
  have ht (k : ℕ) (hk : k≤N) : (k:ℝ)*δ∈Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [←hδN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ.le
  have H (k : ℕ) (hk : k≤N) :
      smoothBaseDistance (1/2) SmoothLift.idLift (vbIsoLift f ((k:ℝ)*δ) (ht k hk))≤
        ENNReal.ofReal ((k:ℝ)*(D*δ^2)) := by
    induction k with
    | zero=>
      have he : vbIsoLift f ((((0:ℕ):ℝ)*δ)) (ht 0 hk)=SmoothLift.idLift := by
        apply SmoothLift.ext_f
        funext x
        rw [vb_iso_f]
        simp [SmoothLift.idLift]
      rw [he,vb_distance_self]
      simp
    | succ k ih=>
      have hk' : k≤N := by omega
      have he : ((k:ℝ)*δ)+δ=((k+1:ℕ):ℝ)*δ := by push_cast; ring
      have hnext : (k:ℝ)*δ+δ∈Icc (0:ℝ) 1 := he.symm ▸ ht (k+1) hk
      have h := hstep ((k:ℝ)*δ) δ (ht k hk') hnext hδ.le hNC
      have h' : vbIsoLift f ((k:ℝ)*δ+δ) hnext=vbIsoLift f (((k+1:ℕ):ℝ)*δ) (ht (k+1) hk) := by
        apply SmoothLift.ext_f
        funext x
        rw [vb_iso_f,vb_iso_f,he]
      rw [h'] at h
      apply (vb_distance_triangle _ _ (vbIsoLift f ((k:ℝ)*δ) (ht k hk')) _).trans
      apply (add_le_add (ih hk') h).trans
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      ring_nf
      exact le_rfl
  have he : vbIsoLift f ((N:ℝ)*δ) (ht N le_rfl)=f := by
    apply SmoothLift.ext_f
    funext x
    rw [vb_iso_f,hδN]
    simp [vbDisp]
  have HN := H N le_rfl
  rw [he] at HN
  apply HN.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [δ]
  field_simp [hNp.ne']
  exact le_rfl

theorem vb_positive_reach (f : SmoothLift) (hpos : ∀ x,0<vbDisp f x) :
    smoothBaseDistance (1/2) SmoothLift.idLift f=0 := by
  obtain ⟨C,D,hC,hD,hstep⟩ := vb_iso_step_cost f hpos
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/C) (D/(ε:ℝ)))
  have hn : 0<(N:ℝ) := lt_trans (div_pos zero_lt_one hC) ((le_max_left _ _).trans_lt hN)
  have hn' : 0<N := by exact_mod_cast hn
  have hNC : (N:ℝ)⁻¹≤C := by
    have hh := (div_lt_iff₀ hC).mp ((le_max_left _ _).trans_lt hN)
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hn).2
    simpa [mul_comm] using hh.le
  apply (vb_iso_grid_cost f hC hD hstep N hn' hNC).trans
  have h := (div_lt_iff₀ hε').mp ((le_max_right _ _).trans_lt hN)
  have H : D/(N:ℝ)≤(ε:ℝ) := (div_le_iff₀ hn).2 (by simpa [mul_comm] using h.le)
  simpa using ENNReal.ofReal_le_ofReal H

#print axioms vb_positive_reach
end VirasoroFull
