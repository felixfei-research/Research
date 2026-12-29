import ASEPActualVacancyHighLowUniformBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyLowInputUniformBound (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
      (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
      (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1),
      let V:=actualLowTaggedDegree r j u hu
      let hV:=actualLowTaggedDegree_l2 r j u hu
      let FV:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (V n) (hV n)
      let MV:=fun n=>actualVacancyDegreeOutput ρ a V n
      let hMV:=fun n=>actualVacancyDegreeOutput_l2 ρ a V hV n
      (∑'n,homogeneousSqMass n (fun B=>actualVacancyDegreeOutput ρ a FV n B-
        actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (MV n) (hMV n) B))≤
        K*((∑'n,complexExchangeEnergy n (u n))+∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)):=by
  obtain ⟨K,hK,hKb⟩:=actualVacancyGeneralLowQuantitative γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail
  refine ⟨4*K,by finiteness,?_⟩
  intro u hu hcard hE hW p hp hb V hV FV MV hMV
  let hL:=actualGlobalLowTaggedL2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail
  let v:=actualGlobalLowTaggedLp r j u hu hL
  have ha:∀n B,B.card=n→V n B=v B:=actualLowTaggedPack_agree r j u hu
  rw [actualPackedVacancyCommutatorDegreeMass p hp hb ρ hρ0 hρ.le a v V hV ha]
  have H:‖actualVacancyPackedLp ρ hρ0 hρ.le a (actualPackedCutoffLp p hp hb v)-
      actualPackedCutoffLp p hp hb (actualVacancyPackedLp ρ hρ0 hρ.le a v)‖≤2*‖v‖:=by
    apply (norm_sub_le _ _).trans
    have h1:‖actualVacancyPackedLp ρ hρ0 hρ.le a (actualPackedCutoffLp p hp hb v)‖≤‖v‖:=
      (actualVacancyPackedLpNorm ρ hρ0 hρ.le a _).trans (actualPackedCutoffLpNorm p hp hb v)
    have h2:‖actualPackedCutoffLp p hp hb (actualVacancyPackedLp ρ hρ0 hρ.le a v)‖≤‖v‖:=
      (actualPackedCutoffLpNorm p hp hb _).trans (actualVacancyPackedLpNorm ρ hρ0 hρ.le a v)
    linarith
  have hsq:‖actualVacancyPackedLp ρ hρ0 hρ.le a (actualPackedCutoffLp p hp hb v)-
      actualPackedCutoffLp p hp hb (actualVacancyPackedLp ρ hρ0 hρ.le a v)‖^2≤4*‖v‖^2:=by
    have :=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr H;nlinarith
  apply (ENNReal.ofReal_le_ofReal hsq).trans
  rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,actualGlobalCloudL2_mass]
  have h:=hKb u hu hcard hE
  exact (mul_le_mul_left' h 4).trans_eq (by unfold actualFullTaggedCoefficients;ring)

#print axioms actualVacancyLowInputUniformBound
end
end ASEPTwoPin
