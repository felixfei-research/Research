import ASEPActualVacancyLowCompletion
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualTaggedDegreeLp (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):GlobalCloudL2:=
  ⟨actualTaggedDifference j g,memℓp_gen (by simpa using actualTaggedDifference_l2 j g hg)⟩

theorem actualTaggedDegreeLp_sub_mass (j:TaggedShiftKind) (n:ℕ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2)
    (hcf:∀ B,B.card≠n→f B=0) (hcg:∀ B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualTaggedDegreeLp j f hf-actualTaggedDegreeLp j g hg‖^2)≤
      4*(n:ℝ≥0∞)*complexExchangeEnergy n (fun B=>f B-g B):=by
  rw [actualGlobalCloudL2_mass]
  have hh:∀ B,(actualTaggedDegreeLp j f hf-actualTaggedDegreeLp j g hg) B=actualTaggedDifference j (fun B=>f B-g B) B:=by
    intro B
    rw [actualTaggedDifference_sub,lp.coeFn_sub,Pi.sub_apply]
    rfl
  simp_rw [hh]
  have hcard:∀ B,B.card≠n→f B-g B=0:=by intro B h;rw [hcf B h,hcg B h,sub_self]
  have he: (∑' B,ENNReal.ofReal (‖actualTaggedDifference j (fun B=>f B-g B) B‖^2))=
     homogeneousSqMass n (actualTaggedDifference j (fun B=>f B-g B)):=by
    unfold homogeneousSqMass
    apply tsum_congr
    intro B
    split_ifs with h
    · rfl
    · rw [actualTaggedDifference_card j n _ hcard B h]
      simp
  rw [he]
  exact actualTaggedDifferenceEnergy j n _

theorem actualVacancyTaggedDegreeLimit (j:TaggedShiftKind) (n:ℕ) (u:ℕ→ℕ→Finset Site→ℂ)
    (hu:∀k n,Summable fun B=>‖u k n B‖^2) (hcard:∀k n B,B.card≠n→u k n B=0)
    (hCauchy:∀ ε:ℝ,0<ε→∃ N:ℕ,∀ k≥N,∀ l≥N,
      (∑' m,complexExchangeEnergy m (fun B=>u k m B-u l m B))≤ENNReal.ofReal ε):
    ∃ v:GlobalCloudL2,Tendsto (fun k=>actualTaggedDegreeLp j (u k n) (hu k n)) atTop (𝓝 v):=by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let t:=ε^2/(8*((n:ℝ)+1))
  have ht:0<t:=by dsimp [t]; positivity
  obtain ⟨N,hN⟩:=hCauchy t ht
  refine ⟨N,?_⟩
  intro k hk l hl
  have he:complexExchangeEnergy n (fun B=>u k n B-u l n B)≤ENNReal.ofReal t:=
     (ENNReal.le_tsum n).trans (hN k hk l hl)
  have hs:ENNReal.ofReal (‖actualTaggedDegreeLp j (u k n) (hu k n)-actualTaggedDegreeLp j (u l n) (hu l n)‖^2)≤
     4*(n:ℝ≥0∞)*ENNReal.ofReal t:=(actualTaggedDegreeLp_sub_mass j n _ _ _ _ (hcard k n) (hcard l n)).trans (mul_le_mul_left' he _)
  have hreal:‖actualTaggedDegreeLp j (u k n) (hu k n)-actualTaggedDegreeLp j (u l n) (hu l n)‖^2≤4*(n:ℝ)*t:=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    exact hs
  have hstrict:4*(n:ℝ)*t<ε^2:=by
    dsimp [t]
    have hn:0≤(n:ℝ):=by positivity
    have hp:0<8*((n:ℝ)+1):=by positivity
    rw [←mul_div_assoc,div_lt_iff₀ hp]
    nlinarith [sq_pos_of_pos hε,mul_nonneg hn (sq_nonneg ε)]
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (hreal.trans_lt hstrict)

#print axioms actualTaggedDegreeLp_sub_mass
#print axioms actualVacancyTaggedDegreeLimit
end
end ASEPTwoPin
