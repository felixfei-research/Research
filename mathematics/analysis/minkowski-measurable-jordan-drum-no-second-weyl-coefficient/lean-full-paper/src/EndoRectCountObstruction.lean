import EndoRectEnergyMinmax
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def EndoRectAdmissible (a b : ℝ) (s t : Bool) (E : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→endoRectH1 a b, Orthonormal ℝ (endoH1Mass a b ∘ u) ∧
      (∀ i,EndoModeBC s t (u i)) ∧
      ∀ c : Fin d→ℝ, ‖endoH1Grad a b (∑ i,c i • u i)‖^2 ≤ E*(∑ i,(c i)^2)

theorem endo_ortho_sum_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} {v : Fin d→H} (hv : Orthonormal ℝ v) (c : Fin d→ℝ) :
    ‖∑ i,c i • v i‖^2=∑ i,(c i)^2 := by
  rw [←real_inner_self_eq_norm_sq, hv.inner_sum]
  simp [pow_two]

theorem endo_finite_codim_kernel {d : ℕ} {S : Finset (ℕ×ℕ)} (hd : S.card<d)
    (L : (Fin d→ℝ)→ₗ[ℝ](S→ℝ)) : ∃ c,c≠0∧L c=0 := by
  by_contra! h
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro c hc
    by_contra hn
    exact h c hn hc
  have H := Submodule.finrank_le (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj hi] at H
  have HH : d≤S.card := by simpa using H
  omega

theorem endo_rect_count_upper {a b E : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (d : ℕ)
    (h : EndoRectAdmissible a b s t E d) : d≤(endoModeFinset a b s t E).card := by
  obtain ⟨u,hO,hBC,hE⟩:=h
  let S := endoModeFinset a b s t E
  by_contra! hd
  let L : (Fin d→ℝ)→ₗ[ℝ](S→ℝ) :=
    { toFun := fun c k => ∑ i,c i*endoMassCoeff s t (u i) k.val
      map_add' := by intro c e;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro c e;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨c,hc,hL⟩ := endo_finite_codim_kernel hd L
  let v := ∑ i,c i • u i
  have hvBC : EndoModeBC s t v :=
    endoModeBC_sum (fun i=>c i • u i) Finset.univ (fun i _=>endoModeBC_smul _ (hBC i))
  have hMass : ‖endoH1Mass a b v‖^2=∑ i,c i^2 := by
    unfold v
    rw [map_sum]
    simp_rw [map_smul]
    exact endo_ortho_sum_norm hO c
  have hcPos : 0<∑ i,c i^2 := by
    have H : ∃ i,c i≠0 := by
      by_contra! H
      exact hc (funext H)
    obtain ⟨i,hi⟩ := H
    exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg (c i)) (Finset.mem_univ i))
  have hM : endoH1Mass a b v≠0 := by
    intro H
    rw [H,norm_zero] at hMass
    simp at hMass
    linarith
  have hZ (k : ℕ×ℕ) (hk : k∈S) : endoMassCoeff s t v k=0 := by
    change ⟪endoModeLp a b s t k,endoH1Mass a b v⟫_ℝ=0
    unfold v
    rw [map_sum,inner_sum]
    simp_rw [map_smul,real_inner_smul_right]
    exact congrFun hL ⟨k,hk⟩
  have hL' := endo_low_modes_obstruction ha hb s t v hvBC hM hZ
  rw [hMass] at hL'
  exact (not_lt_of_ge (hE c)) hL'

#print axioms endo_finite_codim_kernel
#print axioms endo_rect_count_upper
end EndoConnected
