import ASEPActualRPCompletionCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualEnergyEquivalent (n : ℕ) (f g : ℕ→Finset Site→ℂ) : Prop :=
  ∀ ε>0, ∃ N:ℕ, ∀ i≥N, complexExchangeEnergy n (fun B=>f i B-g i B)≤ENNReal.ofReal (ε^2)

theorem actualRPCompletion_exists (n:ℕ) (hn:0<n) (f g:ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hg:∀ k,Summable fun B=>‖g k B‖^2)
    (hfcard:∀ k B,B.card≠n→f k B=0) (hgcard:∀ k B,B.card≠n→g k B=0)
    (hEf:∀ k,complexExchangeEnergy n (f k)≠⊤) (hEg:∀ k,complexExchangeEnergy n (g k)≠⊤)
    (hcf:actualEnergyCauchy n f) (hcg:actualEnergyCauchy n g):
    ∃ z:ℂ,Tendsto (fun k=>actualRPFormL2 (f k) (g k)) atTop (𝓝 z):=
  cauchySeq_tendsto_of_complete (actualRP_energyCauchy n hn f g hf hg hfcard hgcard hEf hEg hcf hcg)

theorem actualRPCompletion_independent (n:ℕ) (hn:0<n) (f f' g g':ℕ→Finset Site→ℂ)
    (hf:∀ k,Summable fun B=>‖f k B‖^2) (hf':∀ k,Summable fun B=>‖f' k B‖^2)
    (hg:∀ k,Summable fun B=>‖g k B‖^2) (hg':∀ k,Summable fun B=>‖g' k B‖^2)
    (hfcard:∀ k B,B.card≠n→f k B=0) (hf'card:∀ k B,B.card≠n→f' k B=0)
    (hgcard:∀ k B,B.card≠n→g k B=0) (hg'card:∀ k B,B.card≠n→g' k B=0)
    (hEf':∀ k,complexExchangeEnergy n (f' k)≠⊤) (hEg:∀ k,complexExchangeEnergy n (g k)≠⊤)
    (hcf':actualEnergyCauchy n f') (hcg:actualEnergyCauchy n g)
    (heqf:actualEnergyEquivalent n f f') (heqg:actualEnergyEquivalent n g g')
    (z z':ℂ) (hz:Tendsto (fun k=>actualRPFormL2 (f k) (g k)) atTop (𝓝 z))
    (hz':Tendsto (fun k=>actualRPFormL2 (f' k) (g' k)) atTop (𝓝 z')):
    z=z':=by
  obtain ⟨A,hA,NA,hNA⟩:=actualEnergyCauchy_tail_bound n f' hcf' hEf'
  obtain ⟨B,hB,NB,hNB⟩:=actualEnergyCauchy_tail_bound n g hcg hEg
  have hdiff:Tendsto (fun k=>actualRPFormL2 (f k) (g k)-actualRPFormL2 (f' k) (g' k)) atTop (𝓝 0):=by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C:=20000*(n:ℝ)*(A+B)
    have hC:0≤C:=by positivity
    let δ:=ε/(1+C)
    have hδ:0<δ:=div_pos hε (by positivity)
    obtain ⟨NF,hNF⟩:=heqf δ hδ
    obtain ⟨NG,hNG⟩:=heqg δ hδ
    refine ⟨max (max NA NB) (max NF NG),?_⟩
    intro k hk
    have hkA : NA ≤ k := by omega
    have hkB : NB ≤ k := by omega
    have hkF : NF ≤ k := by omega
    have hkG : NG ≤ k := by omega
    rw [dist_zero_right,actualRPForm_difference (f k) (f' k) (g k) (g' k) (hf k) (hf' k) (hg k) (hg' k)]
    have h1:=actualRPRealEnergyBound n hn (fun b=>f k b-f' k b) (g k)
      (actualL2_sub _ _ (hf k) (hf' k)) (hg k)
      (fun b h=>by simp [hfcard k b h,hf'card k b h]) (hgcard k)
      δ B hδ.le hB (hNF k hkF) (hNB k hkB)
    have h2:=actualRPRealEnergyBound n hn (f' k) (fun b=>g k b-g' k b)
      (hf' k) (actualL2_sub _ _ (hg k) (hg' k)) (hf'card k)
      (fun b h=>by simp [hgcard k b h,hg'card k b h])
      A δ hA hδ.le (hNA k hkA) (hNG k hkG)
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
  exact sub_eq_zero.mp (tendsto_nhds_unique (hz.sub hz') hdiff)

#print axioms actualRPCompletion_exists
#print axioms actualRPCompletion_independent
end
end ASEPTwoPin
