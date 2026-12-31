import EndoCompactNormMax
import EndoHilbertWeakSubsequence
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem endo_finite_weak_strong (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (u : ℕ→H) (hW : ∀ L : H→L[ℝ]ℝ,Tendsto (fun n=>L (u n)) atTop (𝓝 0)) :
    Tendsto (fun n=>K.starProjection (u n)) atTop (𝓝 0) := by
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  let b:=stdOrthonormalBasis ℝ K
  let P := K.orthogonalProjection
  have hB (i : Fin (Module.finrank ℝ K)) :
      Tendsto (fun n=>b.repr (P (u n)) i) atTop (𝓝 0) := by
    have H := hW ((innerSL ℝ (b i)).comp P)
    simpa only [ContinuousLinearMap.comp_apply,OrthonormalBasis.repr_apply_apply] using H
  have hS : Tendsto (fun n=>∑ i,b.repr (P (u n)) i • b i) atTop (𝓝 (∑ i : Fin (Module.finrank ℝ K),(0:ℝ) • b i)) :=
    tendsto_finset_sum _ (fun i _=>(hB i).smul tendsto_const_nhds)
  simp only [zero_smul,Finset.sum_const_zero,OrthonormalBasis.sum_repr] at hS
  exact K.subtypeL.continuous.continuousAt.tendsto.comp hS

theorem endo_finite_rows_compact (J : H→L[ℝ] F)
    (hRows : ∀ δ : ℝ,0<δ→∃ (d : ℕ) (L : Fin d→(H→L[ℝ]ℝ)),
      ∀ w:H,(∀ i,L i w=0)→‖J w‖≤δ*‖w‖) :
    EndoSequentialCompactLinear J := by
  intro u hu
  obtain ⟨M,hM⟩:=hu
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  obtain ⟨v,φ,hφ,hv,hW⟩:=endo_hilbert_weak_subseq u M hM
  let w (n : ℕ):=u (φ n)-v
  have hw (n : ℕ) : ‖w n‖≤2*M := (norm_sub_le _ _).trans (by linarith [hM (φ n),hv])
  have hWeak (L : H→L[ℝ]ℝ) : Tendsto (fun n=>L (w n)) atTop (𝓝 0) := by
    simpa [w,map_sub] using (hW L).sub (tendsto_const_nhds : Tendsto (fun n : ℕ=>L v) atTop (𝓝 (L v)))
  refine ⟨J v,φ,hφ,?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/(8*(M+1))
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨d,L,hL⟩:=hRows δ hδ
  let z (i : Fin d) := (InnerProductSpace.toDual ℝ H).symm (L i)
  let K := Submodule.span ℝ (range z)
  letI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite _ (finite_range _)
  letI : CompleteSpace K := FiniteDimensional.complete ℝ K
  let P := K.starProjection
  have hP : Tendsto (fun n=>P (w n)) atTop (𝓝 0) := endo_finite_weak_strong K w hWeak
  have hJP := J.continuous.continuousAt.tendsto.comp hP
  rw [map_zero] at hJP
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hJP (ε/2) (by linarith)
  refine ⟨N,fun n hn=>?_⟩
  let r:=w n-P (w n)
  have hr : r∈Kᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hLr (i : Fin d) : L i r=0 := by
    rw [←InnerProductSpace.toDual_symm_apply (x:=r) (y:=L i)]
    exact (Submodule.mem_orthogonal K r).mp hr _ (Submodule.subset_span (mem_range_self i))
  have hPn : ‖P (w n)‖≤‖w n‖ := K.norm_starProjection_apply_le _
  have hR : ‖r‖≤4*M := (norm_sub_le _ _).trans (by linarith [hw n,hPn])
  have hδM : δ*(4*M)<ε/2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0<8*(M+1) by positivity)).mpr
    nlinarith
  have hJr : ‖J r‖<ε/2 := ((hL r hLr).trans (mul_le_mul_of_nonneg_left hR hδ.le)).trans_lt hδM
  have hJp := hN n hn
  rw [dist_zero_right] at hJp
  change ‖J (P (w n))‖<ε/2 at hJp
  rw [dist_eq_norm]
  change ‖J (u (φ n))-J v‖<ε
  rw [←map_sub]
  change ‖J (w n)‖<ε
  have hEq : w n=r+P (w n) := by dsimp [r];abel
  rw [hEq,map_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

#print axioms endo_finite_weak_strong
#print axioms endo_finite_rows_compact
end EndoConnected
