import ASEPActualEnergyCauchyBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualRP_energyCauchy (n:ℕ) (hn:0<n) (f g:ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hg:∀ k,Summable fun B=>‖g k B‖^2)
    (hfcard:∀ k B,B.card≠n→f k B=0) (hgcard:∀ k B,B.card≠n→g k B=0)
    (hEf:∀ k,complexExchangeEnergy n (f k)≠⊤) (hEg:∀ k,complexExchangeEnergy n (g k)≠⊤)
    (hcf:actualEnergyCauchy n f) (hcg:actualEnergyCauchy n g):
    CauchySeq (fun k=>actualRPFormL2 (f k) (g k)):=by
  obtain ⟨A,hA,NA,hNA⟩:=actualEnergyCauchy_tail_bound n f hcf hEf
  obtain ⟨B,hB,NB,hNB⟩:=actualEnergyCauchy_tail_bound n g hcg hEg
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C:=20000*(n:ℝ)*(A+B)
  have hC:0≤C:=by positivity
  let δ:=ε/(1+C)
  have hδ:0<δ:=div_pos hε (by positivity)
  obtain ⟨NF,hNF⟩:=hcf δ hδ
  obtain ⟨NG,hNG⟩:=hcg δ hδ
  refine ⟨max (max NA NB) (max NF NG),?_⟩
  intro i hi j hj
  have hiA: NA ≤ i :=by omega
  have hjA: NA ≤ j :=by omega
  have hiB: NB ≤ i :=by omega
  have hiF: NF ≤ i :=by omega
  have hjF: NF ≤ j :=by omega
  have hiG: NG ≤ i :=by omega
  have hjG: NG ≤ j :=by omega
  rw [dist_eq_norm,actualRPForm_difference (f i) (f j) (g i) (g j) (hf i) (hf j) (hg i) (hg j)]
  have h1:=actualRPRealEnergyBound n hn (fun b=>f i b-f j b) (g i)
    (actualL2_sub _ _ (hf i) (hf j)) (hg i)
    (fun b h=>by simp [hfcard i b h,hfcard j b h]) (hgcard i)
    δ B hδ.le hB (hNF i hiF j hjF) (hNB i hiB)
  have h2:=actualRPRealEnergyBound n hn (f j) (fun b=>g i b-g j b)
    (hf j) (actualL2_sub _ _ (hg i) (hg j)) (hfcard j)
    (fun b h=>by simp [hgcard i b h,hgcard j b h])
    A δ hA hδ.le (hNA j hjA) (hNG i hiG j hjG)
  apply (norm_add_le _ _).trans_lt
  have H:δ*C<ε:=by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by linarith : 0<1+C)).2
    nlinarith
  calc
    _≤20000*(n:ℝ)*δ*B+20000*(n:ℝ)*A*δ:=add_le_add h1 h2
    _=δ*C:=by dsimp [C];ring
    _<ε:=H

#print axioms actualRP_energyCauchy
end
end ASEPTwoPin
