import ASEPActualVacancyLowLinearity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev GlobalCloudL2:=lp (fun _:Finset Site=>ℂ) 2

def actualGlobalLowTaggedLp (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (hL:Summable fun B=>‖actualGlobalLowTaggedOutput r j u hu B‖^2):GlobalCloudL2:=
  ⟨actualGlobalLowTaggedOutput r j u hu,memℓp_gen (by simpa using hL)⟩

theorem actualGlobalCloudL2_mass (u:GlobalCloudL2):
    ENNReal.ofReal (‖u‖^2)=∑' B:Finset Site,ENNReal.ofReal (‖u B‖^2):=by
  have h:‖u‖^2=∑' B:Finset Site,‖u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u
  rw [h,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _)]
  simpa using (lp.memℓp u).summable (by norm_num)

theorem actualVacancyGlobalLowCauchy (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (u:ℕ→ℕ→Finset Site→ℂ) (hu:∀ k n,Summable fun B=>‖u k n B‖^2)
    (hcard:∀ k n B,B.card≠n→u k n B=0)
    (hE:∀ k l,(∑' n,complexExchangeEnergy n (fun B=>u k n B-u l n B))≠⊤)
    (hL:∀ k,Summable fun B=>‖actualGlobalLowTaggedOutput r j (u k) (hu k) B‖^2)
    (hCauchy:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
      (∑' n,complexExchangeEnergy n (fun B=>u k n B-u l n B))+
       (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (fun X=>actualTaggedDifference j (fun Y=>u k X.card Y-u l X.card Y) X) B‖^2))≤ENNReal.ofReal ε):
    ∃ v:GlobalCloudL2,Tendsto (fun k=>actualGlobalLowTaggedLp r j (u k) (hu k) (hL k)) atTop (𝓝 v):=by
  obtain ⟨K,hK,hKbound⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let t:=ε^2/(2*(K.toReal+1))
  have ht:0<t:=by dsimp [t]; positivity
  obtain ⟨N,hN⟩:=hCauchy t ht
  refine ⟨N,?_⟩
  intro k hk l hl
  have hcl:∀ n B,B.card≠n→u k n B-u l n B=0:=by
    intro n B h;rw [hcard k n B h,hcard l n B h,sub_self]
  have hh:=hKbound (fun n B=>u k n B-u l n B) (fun n=>actualL2_sub _ _ (hu k n) (hu l n)) hcl (hE k l)
  let F:=actualGlobalLowTaggedLp r j (u k) (hu k) (hL k)
  let G:=actualGlobalLowTaggedLp r j (u l) (hu l) (hL l)
  have he:ENNReal.ofReal (‖F-G‖^2)≤K*ENNReal.ofReal t:=by
    rw [actualGlobalCloudL2_mass]
    have hsub:∀ B:Finset Site,(F-G) B=actualGlobalLowTaggedOutput r j (fun n X=>u k n X-u l n X) (fun n=>actualL2_sub _ _ (hu k n) (hu l n)) B:=by
      intro B
      rw [actualGlobalLowTaggedOutput_sub r j (u k) (u l) (hu k) (hu l),lp.coeFn_sub,Pi.sub_apply]
      rfl
    simp_rw [hsub]
    exact hh.trans (mul_le_mul_left' (hN k hk l hl) K)
  have he':‖F-G‖^2≤K.toReal*t:=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hK]
    exact he
  have hstrict:K.toReal*t<ε^2:=by
    dsimp [t]
    have hpos:0<2*(K.toReal+1):=by positivity
    rw [←mul_div_assoc,div_lt_iff₀ hpos]
    nlinarith [sq_pos_of_pos hε,mul_nonneg (ENNReal.toReal_nonneg (a:=K)) (sq_nonneg ε)]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (he'.trans_lt hstrict)

#print axioms actualGlobalCloudL2_mass
#print axioms actualVacancyGlobalLowCauchy
end
end ASEPTwoPin
