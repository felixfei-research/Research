import ASEPActualVacancyTaggedDegreeLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualCloudLpPointwiseLimit (u:ℕ→GlobalCloudL2) (v:GlobalCloudL2)
    (h:Tendsto u atTop (𝓝 v)) (B:Finset Site):
    Tendsto (fun k=>u k B) atTop (𝓝 (v B)):=by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,?_⟩
  intro k hk
  have H:=hN k hk
  rw [dist_eq_norm] at H ⊢
  exact (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (u k-v) B).trans_lt H

def actualFullVacancyLp (ρ:ℝ) (a:Site) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hW:Summable fun B=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2):GlobalCloudL2:=
  ⟨actualVacancyBlock ρ a (actualFullTaggedCoefficients j u),memℓp_gen (by simpa using hW)⟩

theorem actualFullVacancyLpLimit (ρ:ℝ) (a:Site) (j:TaggedShiftKind) (u:ℕ→ℕ→Finset Site→ℂ)
    (hW:∀ k,Summable fun B=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B‖^2)
    (hCauchy:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
       (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B-
           actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u l)) B‖^2))≤ENNReal.ofReal ε):
    ∃ W:GlobalCloudL2,Tendsto (fun k=>actualFullVacancyLp ρ a j (u k) (hW k)) atTop (𝓝 W):=by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=hCauchy ((ε/2)^2) (by positivity)
  refine ⟨N,?_⟩
  intro k hk l hl
  let F:=actualFullVacancyLp ρ a j (u k) (hW k)
  let G:=actualFullVacancyLp ρ a j (u l) (hW l)
  have h:ENNReal.ofReal (‖F-G‖^2)≤ENNReal.ofReal ((ε/2)^2):=by
    rw [actualGlobalCloudL2_mass]
    exact hN k hk l hl
  have hh:‖F-G‖^2≤(ε/2)^2:=(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h
  rw [dist_eq_norm]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hh).trans_lt (by linarith)

theorem actualVacancyLimitComponentExact (ρ:ℝ) (a:Site) (j:TaggedShiftKind)
    (u:ℕ→ℕ→Finset Site→ℂ) (hu:∀ k n,Summable fun B=>‖u k n B‖^2)
    (hW:∀ k,Summable fun B=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (u k)) B‖^2)
    (V:ℕ→GlobalCloudL2) (hV:∀n,Tendsto (fun k=>actualTaggedDegreeLp j (u k n) (hu k n)) atTop (𝓝 (V n)))
    (W:GlobalCloudL2) (hWlim:Tendsto (fun k=>actualFullVacancyLp ρ a j (u k) (hW k)) atTop (𝓝 W)):
    ∀ B:Finset Site,W B=actualVacancyBlock ρ a (fun X=>V X.card X) B:=by
  intro B
  have h1:=actualCloudLpPointwiseLimit _ W hWlim B
  have h2:∀X:Finset Site,Tendsto (fun k=>actualFullTaggedCoefficients j (u k) X) atTop (𝓝 (V X.card X)):=by
    intro X
    exact actualCloudLpPointwiseLimit _ _ (hV X.card) X
  apply tendsto_nhds_unique h1
  by_cases h:a∈B
  · rw [actualVacancyBlock_occ ρ a _ B h]
    have hh:=((h2 B).const_mul (ρ:ℂ)).sub ((h2 (B.erase a)).const_mul (Real.sqrt (ρ*(1-ρ)):ℂ))
    apply hh.congr'
    exact Eventually.of_forall (fun k=>(actualVacancyBlock_occ ρ a _ B h).symm)
  · rw [actualVacancyBlock_empty ρ a _ B h]
    have hh:=((h2 B).const_mul (1-(ρ:ℂ))).sub ((h2 (insert a B)).const_mul (Real.sqrt (ρ*(1-ρ)):ℂ))
    apply hh.congr'
    exact Eventually.of_forall (fun k=>(actualVacancyBlock_empty ρ a _ B h).symm)

#print axioms actualFullVacancyLpLimit
#print axioms actualVacancyLimitComponentExact
end
end ASEPTwoPin
