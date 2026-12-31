import EndoOrderedEigenPrefix
import EndoRectCountObstruction
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def EndoMassCeiling (J : H→L[ℝ] F) (c : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→H,Orthonormal ℝ u ∧ ∀ a : Fin d→ℝ, c*(∑ i,(a i)^2)≤‖J (∑ i,a i • u i)‖^2

theorem endo_spectral_prefix_lower {J : H→L[ℝ] F} {d : ℕ} (P : EndoEigenPrefix J d) {c : ℝ}
    (hc : ∀ i,c≤P.μ i) : EndoMassCeiling J c d := by
  refine ⟨P.v,P.orthonormal,fun a=>?_⟩
  have H : endoGram J (∑ i,a i • P.v i)=∑ i,(a i*P.μ i) • P.v i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,P.eigen,smul_smul]
  rw [←real_inner_self_eq_norm_sq,←endo_gram_inner,H,P.orthonormal.inner_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh:=mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (a i))
  simpa [pow_two,mul_assoc,mul_left_comm,mul_comm] using hh

theorem endo_codim_fin_kernel {d k : ℕ} (h : k<d)
    (L : (Fin d→ℝ)→ₗ[ℝ](Fin k→ℝ)) : ∃ a,a≠0∧L a=0 := by
  by_contra! H
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    by_contra hn
    exact H x hn hx
  have hr := Submodule.finrank_le (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj hi] at hr
  have hh : d≤k := by simpa using hr
  omega

theorem endo_ceiling_residual {J : H→L[ℝ] F} {k d : ℕ} {c : ℝ} (hkd : k<d)
    (v : Fin k→H) (h : EndoMassCeiling J c d) :
    ∃ w : H,w≠0 ∧ w∈endoResidual v ∧ c*‖w‖^2≤‖J w‖^2 := by
  obtain ⟨u,hO,hJ⟩:=h
  let L : (Fin d→ℝ)→ₗ[ℝ](Fin k→ℝ) :=
    { toFun := fun a j=>∑ i,a i*⟪v j,u i⟫_ℝ
      map_add' := by intro a b;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨a,ha,hL⟩:=endo_codim_fin_kernel hkd L
  let w:=∑ i,a i • u i
  have hw : ‖w‖^2=∑ i,(a i)^2 := endo_ortho_sum_norm hO a
  have hw' : w≠0 := by
    intro H
    rw [H,norm_zero] at hw
    have he : ∃ i,a i≠0 := by by_contra! H;exact ha (funext H)
    obtain ⟨i,hi⟩:=he
    have H' := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg (a i)) (Finset.mem_univ i))
    linarith
  refine ⟨w,hw', (endo_residual_mem _ _).mpr (fun j=>?_ ),?_⟩
  · unfold w
    rw [inner_sum]
    simp_rw [real_inner_smul_right]
    exact congrFun hL j
  · rw [hw]
    exact hJ a

structure EndoSpectralCut (J : H→L[ℝ] F) (c : ℝ) (d : ℕ) where
  eigs : EndoEigenPrefix J d
  low : ∀ i,c≤eigs.μ i
  strict : ∀ w : H,w≠0→w∈endoResidual eigs.v→‖J w‖^2<c*‖w‖^2

theorem endo_prefix_extend_good (J : H→L[ℝ] F) (hJ : Function.Injective J) (hC : EndoSequentialCompactLinear J)
    {n : ℕ} {c : ℝ} (P : EndoEigenPrefix J n) (hP : ∀ i,c≤P.μ i)
    (w : H) (hw : w≠0) (hW : w∈endoResidual P.v) (hL : c*‖w‖^2≤‖J w‖^2) :
    ∃ Q : EndoEigenPrefix J (n+1),∀ i,c≤Q.μ i := by
  have hS : endoResidual P.v≠⊥ := by
    intro h
    rw [h,Submodule.mem_bot] at hW
    exact hw hW
  obtain ⟨x,q,hq,hx,hxS,hGram,hMax⟩:=endo_residual_top_eigen J hJ hC P.v P.μ P.eigen hS
  have hq' : c≤q := by
    exact le_of_mul_le_mul_right (hL.trans (hMax w hW)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw))
  have hOrth:∀ i,⟪P.v i,x⟫_ℝ=0:=(endo_residual_mem P.v x).mp hxS
  refine ⟨⟨Fin.snoc P.v x,Fin.snoc P.μ q,?_,?_,?_,?_⟩,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc_last,inner_self_eq_norm_sq_to_K,hx]
      | cast j => simp [Fin.snoc_last,Fin.snoc_castSucc,Ne.symm (Fin.castSucc_ne_last j),inner_eq_zero_symm.mp (hOrth j)]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_ne_last i,hOrth i]
      | cast j => simpa [Fin.snoc_castSucc,Fin.castSucc_inj] using (orthonormal_iff_ite.mp P.orthonormal i j)
  · intro i
    induction i using Fin.lastCases with
    | last=>simpa using hq
    | cast i=>simpa using P.pos i
  · intro i
    induction i using Fin.lastCases with
    | last=>simpa using hGram
    | cast i=>simpa using P.eigen i
  · intro i y hy
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      apply hMax
      apply (endo_residual_mem P.v y).mpr
      intro j
      simpa using hy j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      rw [Fin.snoc_castSucc]
      apply P.maximal i y
      intro j hj
      simpa using hy j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · intro i
    induction i using Fin.lastCases with
    | last=>simpa using hq'
    | cast i=>simpa using hP i

theorem endo_ceiling_prefix_exists (J : H→L[ℝ] F) (hJ : Function.Injective J) (hC : EndoSequentialCompactLinear J)
    {c : ℝ} {d : ℕ} (h : EndoMassCeiling J c d) (k : ℕ) (hk : k≤d) :
    ∃ P : EndoEigenPrefix J k,∀ i,c≤P.μ i := by
  induction k with
  | zero =>
    refine ⟨⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_⟩,fun i=>Fin.elim0 i⟩
    · rw [orthonormal_iff_ite];exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
  | succ k ih =>
    obtain ⟨P,hP⟩:=ih (by omega)
    obtain ⟨w,hw,hW,hL⟩:=endo_ceiling_residual (by omega : k<d) P.v h
    exact endo_prefix_extend_good J hJ hC P hP w hw hW hL

theorem endo_finite_spectral_cut (J : H→L[ℝ] F) (hJ : Function.Injective J) (hC : EndoSequentialCompactLinear J)
    {c : ℝ} {d : ℕ} (h : EndoMassCeiling J c d) (hmax : ¬EndoMassCeiling J c (d+1)) :
    Nonempty (EndoSpectralCut J c d) := by
  obtain ⟨P,hP⟩:=endo_ceiling_prefix_exists J hJ hC h d le_rfl
  refine ⟨⟨P,hP,fun w hw hW=>?_⟩⟩
  by_contra! H
  obtain ⟨Q,hQ⟩:=endo_prefix_extend_good J hJ hC P hP w hw hW H
  exact hmax (endo_spectral_prefix_lower Q hQ)

#print axioms endo_ceiling_residual
#print axioms endo_finite_spectral_cut
end EndoConnected
