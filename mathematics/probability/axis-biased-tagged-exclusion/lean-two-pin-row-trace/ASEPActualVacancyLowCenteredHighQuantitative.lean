import ASEPActualPalmCompletedPlateauBulkStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualEnnrealTsumNatZeroSucc (f:ℕ→ℝ≥0∞):(∑'n,f n)=f 0+∑'k,f (k+1):=by
  let g:=fun n:ℕ=>if n=0 then 0 else f n
  have hs:Function.support g⊆{n:ℕ|0<n}:=by
    intro n hn
    by_contra he
    have h:n=0:=by simpa using he
    subst n;exact hn (by simp [g])
  have he:f=(fun n=>(if n=0 then f 0 else 0)+g n):=by
    funext n;by_cases hh:n=0 <;> simp [g,hh]
  have h1:(∑'n:ℕ,if n=0 then f 0 else 0)=f 0:=by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn;simp [hn]
  conv_lhs=>rw [he,ENNReal.tsum_add,h1]
  congr 1
  rw [←tsum_subtype_eq_of_support_subset hs]
  let e:ℕ≃{n:ℕ//0<n}:=⟨fun k=>⟨k+1,by omega⟩,fun k=>k.val-1,by intro k;simp,by intro k;apply Subtype.ext;change k.val-1+1=k.val;omega⟩
  change (∑'n:{n:ℕ//0<n},g n.val)=_
  rw [←e.tsum_eq (fun n=>g n.val)]
  simp [g,e]

theorem actualVacancyLowCenteredHighQuantitative (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤) (b:VacancyCenteredKind),
      (∑'n,homogeneousSqMass n (actualVacancyLowCenteredHigh b a r j u hu n))≤
        K*((∑'n,complexExchangeEnergy n (u n))+
          ∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)):=by
  obtain ⟨K,hK,hKb⟩:=actualVacancyHighInputLowBounds γ c C hγ hγ1 hc hC r hr hrtail j a
  obtain ⟨L,hL,hLb⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail
  refine ⟨16+2*(K+L),by finiteness,?_⟩
  intro u hu hcard hE b
  let E:=fun n=>complexExchangeEnergy n (u n)
  let M:=∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
  let W:=fun n=>homogeneousSqMass n (actualLowTaggedDegree r j u hu n)
  let f:=fun n=>homogeneousSqMass n (actualVacancyLowCenteredHigh b a r j u hu n)
  have hW:(∑'n,W n)≤L*((∑'n,E n)+M):=by
    unfold W
    rw [actualLowTaggedDegreeMassDisintegrate]
    exact hLb u hu hcard hE
  have hshift(w:ℕ): (∑'k:ℕ,2*(K*E (k+w)+W (k+w)))≤2*(K+L)*((∑'n,E n)+M):=by
    have hE':(∑'k:ℕ,E (k+w))≤∑'n,E n:=ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E
    have hW':(∑'k:ℕ,W (k+w))≤∑'n,W n:=ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) W
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left]
    calc
      _≤2*(K*(∑'n,E n)+L*((∑'n,E n)+M)):=mul_le_mul_left' (add_le_add (mul_le_mul_left' hE' K) (hW'.trans hW)) 2
      _≤_:=by rw [mul_assoc,add_mul];exact mul_le_mul_left' (add_le_add_right (mul_le_mul_left' (le_add_of_nonneg_right (zero_le _)) K) _) 2
  have hzero:f 0≤16*((∑'n,E n)+M):=by
    cases b
    · simp [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,homogeneousSqMass]
    · have he:actualHighTaggedOutput r j u hu 0=0:=by unfold actualHighTaggedOutput actualHighDegreeOutput;simp
      simp [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,he,actualPinCreation,pinSlice,homogeneousSqMass]
    · change homogeneousSqMass 0 (actualLowOutputBlock 0 (r 0) (pinSlice a (actualHighTaggedOutput r j u hu 1)) _)≤_
      rw [actualLowOutputBlock,dif_neg (by omega)]
      apply (actualVacancyPinSliceMass 0 a _).trans
      have H:=actualHighTaggedOutputMass j 1 (r 1) (u 1) (hu 1)
      norm_num at H
      change homogeneousSqMass 1 (actualHighTaggedOutput r j u hu 1)≤16*E 1 at H
      exact H.trans (mul_le_mul_left' ((ENNReal.le_tsum 1).trans (le_add_of_nonneg_right (zero_le _))) _)
  have hsucc:(∑'k,f (k+1))≤2*(K+L)*((∑'n,E n)+M):=by
    cases b
    · have hf:∀k,f (k+1)≤2*(K*E k+W k):=by
        intro k
        simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass,E,W] using (hKb u hu hcard hE k).1
      exact (ENNReal.tsum_le_tsum hf).trans (by simpa using hshift 0)
    · have hf:∀k,f (k+1)≤2*(K*E (k+1)+W (k+1)):=by
        intro k
        simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass,E,W] using (hKb u hu hcard hE k).2.1
      exact (ENNReal.tsum_le_tsum hf).trans (hshift 1)
    · have hf:∀k,f (k+1)≤2*(K*E (k+2)+W (k+2)):=by
        intro k
        simpa [f,actualVacancyLowCenteredHigh,actualLowOutputBlock,actualVacancyCenteredBlock,actualDegreeLowMass,E,W] using (hKb u hu hcard hE k).2.2
      exact (ENNReal.tsum_le_tsum hf).trans (hshift 2)
  change (∑'n,f n)≤_
  rw [actualEnnrealTsumNatZeroSucc,add_mul]
  exact add_le_add hzero hsucc

#print axioms actualEnnrealTsumNatZeroSucc
#print axioms actualVacancyLowCenteredHighQuantitative
end
end ASEPTwoPin
