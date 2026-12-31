import EndoGlobalSpectralRows
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def endoGlobalUpperCount {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) : ℕ :=
  ∑ k ∈ (endo_tile_count_finite hd hD q hE).toFinset,endoTileMixedCount D q E k

theorem endo_global_upper_count_real {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    (endoGlobalUpperCount hd hD q hE : ℝ)=(∑' k : TileId q,(endoTileMixedCount D q E k:ℝ)) := by
  unfold endoGlobalUpperCount
  rw [Nat.cast_sum]
  symm
  apply tsum_eq_sum
  intro k hk
  have h : endoTileMixedCount D q E k=0 := by
    by_contra h
    exact hk (Set.Finite.mem_toFinset _ |>.mpr h)
  simp [h]

theorem endo_fintype_codim {d : ℕ} {K : Type*} [Fintype K] (hd : Fintype.card K<d)
    (L : (Fin d→ℝ)→ₗ[ℝ](K→ℝ)) : ∃ c,c≠0∧L c=0 := by
  by_contra! h
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro c hc
    by_contra hn
    exact h c hn hc
  have H := Submodule.finrank_le (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj hi] at H
  have HH : d≤Fintype.card K := by simpa using H
  omega

theorem endo_global_admissible_upper {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) (d : ℕ)
    (h : TraceFormAdmissible (endoMixedGlobalForm D q (printedBlockSignal q)) E d) :
    d≤endoGlobalUpperCount hd hD q hE := by
  classical
  obtain ⟨S,L,hS,hStrict⟩:=endo_global_spectral_rows hd hD q hE
  obtain ⟨u,hu,hO,hEn⟩:=h
  let K := Σ k:S,Fin (endoTileMixedCount D q E k.val)
  have hCard : Fintype.card K=∑ k∈S,endoTileMixedCount D q E k := by
    simp [K,Fintype.card_sigma,Finset.sum_attach]
  have hCount : ∑ k∈S,endoTileMixedCount D q E k=endoGlobalUpperCount hd hD q hE := by
    have H : ((∑ k∈S,endoTileMixedCount D q E k):ℝ)=(endoGlobalUpperCount hd hD q hE:ℝ) := by
      rw [endo_global_upper_count_real]
      symm
      exact tsum_eq_sum (fun k hk=>by simp [hS k hk])
    exact_mod_cast H
  by_contra! hh
  have hK : Fintype.card K<d := by rw [hCard,hCount];exact hh
  let M : (Fin d→ℝ)→ₗ[ℝ](K→ℝ) :=
    { toFun := fun c k=>∑ i,c i*L k.1.val k.2 (u i)
      map_add' := by intro a b;funext j;simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b;funext j;simp [Finset.mul_sum,mul_assoc] }
  obtain ⟨c,hc,hM⟩:=endo_fintype_codim hK M
  let w:=∑ i,c i • u i
  have hw : w∈endoMixedGlobalForm D q (printedBlockSignal q) :=
    Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (hu i)
  have hMass : ‖w.1‖^2=∑ i,c i^2 := by
    change ‖(LinearMap.fst ℝ PlaneMass PlaneGrad) (∑ i,c i • u i)‖^2=_
    rw [map_sum]
    simp_rw [map_smul]
    exact endo_ortho_sum_norm hO c
  have hw1 : w.1≠0 := by
    intro he
    rw [he,norm_zero] at hMass
    have H : ∃ i,c i≠0 := by by_contra! H;exact hc (funext H)
    obtain ⟨i,hi⟩:=H
    have H' := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun i _=>sq_nonneg (c i)) (Finset.mem_univ i))
    linarith
  have hL (k : TileId q) (hk:k∈S) (i : Fin (endoTileMixedCount D q E k)) : L k i w=0 := by
    unfold w
    rw [map_sum]
    simp_rw [map_smul,smul_eq_mul]
    exact congrFun hM ⟨⟨k,hk⟩,i⟩
  have H := hStrict w hw hw1 hL
  rw [hMass] at H
  have hG : w.2=∑ i,c i • (u i).2 := by
    change (LinearMap.snd ℝ PlaneMass PlaneGrad) (∑ i,c i • u i)=_
    rw [map_sum]
    simp_rw [map_smul]
    rfl
  rw [hG] at H
  exact (not_lt_of_ge (hEn c)) H

#print axioms endo_global_upper_count_real
#print axioms endo_global_admissible_upper
end EndoConnected
