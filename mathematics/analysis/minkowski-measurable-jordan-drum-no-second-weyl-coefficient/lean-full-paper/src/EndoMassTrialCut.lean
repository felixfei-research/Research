import EndoFiniteSpectralCut
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def EndoMassTrial (J : H→L[ℝ] F) (E : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→H,Orthonormal ℝ (J ∘ u) ∧ ∀ a : Fin d→ℝ,
    ‖∑ i,a i • u i‖^2≤(1+E)*(∑ i,(a i)^2)

theorem endo_eigs_mass_trial {J : H→L[ℝ] F} {d : ℕ} (P : EndoEigenPrefix J d) {E : ℝ} (hE : 0≤E)
    (hP : ∀ i,(1+E)⁻¹≤P.μ i) : EndoMassTrial J E d := by
  let C (i : Fin d) := (Real.sqrt (P.μ i))⁻¹
  let u (i : Fin d) := C i • P.v i
  have hC (i : Fin d) : C i^2=(P.μ i)⁻¹ := by
    dsimp [C]
    rw [inv_pow,Real.sq_sqrt (P.pos i).le]
  have hO : Orthonormal ℝ (J ∘ u) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪J (C i • P.v i),J (C j • P.v j)⟫_ℝ=_
    rw [←endo_gram_inner,map_smul,real_inner_smul_left,real_inner_smul_right,P.eigen,
      real_inner_smul_right,orthonormal_iff_ite.mp P.orthonormal i j]
    by_cases h:i=j
    · subst j
      simp only [if_true,mul_one]
      have hP' := P.pos i
      rw [show C i*(C i*(P.μ i))=C i^2*P.μ i by ring,hC,inv_mul_cancel₀ hP'.ne']
    · simp [h]
  refine ⟨u,hO,fun a=>?_⟩
  have hU : (∑ i,a i • u i)=∑ i,(a i*C i) • P.v i := by
    apply Finset.sum_congr rfl
    intro i _;exact smul_smul _ _ _
  rw [hU,endo_ortho_sum_norm P.orthonormal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow,hC]
  have hh : (P.μ i)⁻¹≤1+E := by
    apply (inv_le_comm₀ (P.pos i) (by positivity)).mpr
    exact hP i
  rw [mul_comm (a i^2)]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem endo_mass_trial_residual {J : H→L[ℝ] F} {k d : ℕ} {E : ℝ} (hE : 0≤E) (hkd : k<d)
    (v : Fin k→H) (h : EndoMassTrial J E d) :
    ∃ w : H,w≠0 ∧ w∈endoResidual v ∧ (1+E)⁻¹*‖w‖^2≤‖J w‖^2 := by
  obtain ⟨u,hO,hJ⟩:=h
  let L : (Fin d→ℝ)→ₗ[ℝ](Fin k→ℝ) :=
    { toFun := fun a j=>∑ i,a i*⟪v j,u i⟫_ℝ
      map_add' := by intro a b;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨a,ha,hL⟩:=endo_codim_fin_kernel hkd L
  let w:=∑ i,a i • u i
  have hw : ‖J w‖^2=∑ i,(a i)^2 := by
    unfold w
    rw [map_sum]
    simp_rw [map_smul]
    exact endo_ortho_sum_norm hO a
  have hw' : w≠0 := by
    intro H
    rw [H,map_zero,norm_zero] at hw
    have he : ∃ i,a i≠0 := by by_contra! H;exact ha (funext H)
    obtain ⟨i,hi⟩:=he
    have H' := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg (a i)) (Finset.mem_univ i))
    linarith
  refine ⟨w,hw',(endo_residual_mem _ _).mpr (fun j=>?_ ),?_⟩
  · unfold w
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    exact congrFun hL j
  · rw [hw]
    have H := mul_le_mul_of_nonneg_left (hJ a) (inv_nonneg.mpr (by positivity : 0≤1+E))
    rw [←mul_assoc,inv_mul_cancel₀ (by positivity : 1+E≠0),one_mul] at H
    exact H

theorem endo_mass_trial_prefix (J : H→L[ℝ] F) (hJ : Function.Injective J) (hC : EndoSequentialCompactLinear J)
    {E : ℝ} (hE : 0≤E) {d : ℕ} (h : EndoMassTrial J E d) (k : ℕ) (hk : k≤d) :
    ∃ P : EndoEigenPrefix J k,∀ i,(1+E)⁻¹≤P.μ i := by
  induction k with
  | zero =>
    refine ⟨⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_⟩,fun i=>Fin.elim0 i⟩
    · rw [orthonormal_iff_ite];exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
  | succ k ih =>
    obtain ⟨P,hP⟩:=ih (by omega)
    obtain ⟨w,hw,hW,hL⟩:=endo_mass_trial_residual hE (by omega : k<d) P.v h
    exact endo_prefix_extend_good J hJ hC P hP w hw hW hL

theorem endo_mass_trial_spectral_cut (J : H→L[ℝ] F) (hJ : Function.Injective J) (hC : EndoSequentialCompactLinear J)
    {E : ℝ} (hE : 0≤E) {d : ℕ} (h : EndoMassTrial J E d) (hmax : ¬EndoMassTrial J E (d+1)) :
    Nonempty (EndoSpectralCut J (1+E)⁻¹ d) := by
  obtain ⟨P,hP⟩:=endo_mass_trial_prefix J hJ hC hE h d le_rfl
  refine ⟨⟨P,hP,fun w hw hW=>?_⟩⟩
  by_contra! H
  obtain ⟨Q,hQ⟩:=endo_prefix_extend_good J hJ hC P hP w hw hW H
  exact hmax (endo_eigs_mass_trial Q hE hQ)

#print axioms endo_eigs_mass_trial
#print axioms endo_mass_trial_spectral_cut
end EndoConnected
