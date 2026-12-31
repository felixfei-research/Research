import EndoCompactResidualEigen
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace
namespace EndoConnected
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

structure EndoEigenPrefix (J:E→L[ℝ] F) (n:ℕ) where
  v:Fin n→E
  μ:Fin n→ℝ
  orthonormal:Orthonormal ℝ v
  pos:∀ i,0<μ i
  eigen:∀ i,endoGram J (v i)=(μ i:ℝ)•v i
  maximal:∀ (i:Fin n) (x:E), (∀ j:Fin n, j < i → ⟪v j,x⟫_ℝ=0)→‖J x‖^2≤μ i*‖x‖^2

theorem endo_eigen_prefix_extend (J:E→L[ℝ] F) (hJ:Function.Injective J) (hc:EndoSequentialCompactLinear J)
    {n:ℕ} (P:EndoEigenPrefix J n) (hS:endoResidual P.v≠⊥):
    Nonempty (EndoEigenPrefix J (n+1)) := by
  obtain ⟨x,q,hq,hx,hxS,hGram,hMax⟩:=endo_residual_top_eigen J hJ hc P.v P.μ P.eigen hS
  have hOrth:∀ i,⟪P.v i,x⟫_ℝ=0:=(endo_residual_mem P.v x).mp hxS
  refine ⟨⟨Fin.snoc P.v x,Fin.snoc P.μ q,?_,?_,?_,?_⟩⟩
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

theorem endo_eigen_prefix_nonempty (J:E→L[ℝ] F) (hJ:Function.Injective J) (hc:EndoSequentialCompactLinear J)
    (hInf:¬FiniteDimensional ℝ E) (n:ℕ):Nonempty (EndoEigenPrefix J n) := by
  induction n with
  | zero =>
    refine ⟨⟨Fin.elim0,Fin.elim0,?_,?_,?_,?_⟩⟩
    · rw [orthonormal_iff_ite];exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
    · exact fun i=>Fin.elim0 i
  | succ n ih =>
    obtain ⟨P⟩:=ih
    exact endo_eigen_prefix_extend J hJ hc P (endo_residual_nonzero_of_infinite P.v hInf)

theorem endo_eigen_prefix_antitone {J:E→L[ℝ] F} {n:ℕ} (P:EndoEigenPrefix J n):
    Antitone P.μ := by
  intro i j hij
  have H:=P.maximal i (P.v j) (fun k hk=>P.orthonormal.inner_eq_zero (ne_of_lt (hk.trans_le hij)))
  rw [endo_gram_eigen_mass J (P.eigen j),P.orthonormal.norm_eq_one j] at H
  simpa using H

#print axioms endo_eigen_prefix_extend
#print axioms endo_eigen_prefix_nonempty
#print axioms endo_eigen_prefix_antitone
end EndoConnected
