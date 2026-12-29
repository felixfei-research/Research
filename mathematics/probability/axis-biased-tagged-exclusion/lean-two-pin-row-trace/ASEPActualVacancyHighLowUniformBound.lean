import ASEPActualVacancyLowCenteredHighQuantitative
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualDegreeScalarMinusCutoffMassBound (n:ℕ) (s:ℂ) (hs:‖s‖≤1) (p:UnitTorus2→ℝ)
    (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (fun B=>s*g B-actualDegreeBoundedCutoff n p hp hb g hg B)≤4*homogeneousSqMass n g:=by
  apply (homogeneousSqMass_sub n _ _).trans
  apply (mul_le_mul_left' (add_le_add (actualScalarMassContract n s hs g) (actualDegreeBoundedCutoffMass n p hp hb g hg)) 2).trans_eq
  ring

theorem actualVacancyHighLowUniformBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤) (R:ℝ),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let H:=actualHighTaggedOutput r j u hu
      let hH:=actualHighTaggedOutput_l2 r j u hu
      let FH:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (H n) (hH n)
      let hFH:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (H n) (hH n)
      let MH:=fun n=>actualVacancyDegreeOutput ρ a H n
      let hMH:=fun n=>actualVacancyDegreeOutput_l2 ρ a H hH n
      let MFH:=fun n=>actualVacancyDegreeOutput ρ a FH n
      let hMFH:=fun n=>actualVacancyDegreeOutput_l2 ρ a FH hFH n
      let FMH:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (MH n) (hMH n)
      let hFMH:=fun n=>actualDegreeBoundedCutoffL2 n (p n) (hp n) (hb n) (MH n) (hMH n)
      (∑'n,homogeneousSqMass n (actualLowOutputBlock n (r n) (fun B=>MFH n B-FMH n B) (actualL2_sub _ _ (hMFH n) (hFMH n))))≤
        K*((∑'n,complexExchangeEnergy n (u n))+∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)):=by
  obtain ⟨K,hK,hKb⟩:=actualVacancyLowCenteredHighQuantitative γ c C ρ hγ hγ1 hc hC hρ j a r hr hrtail
  let e:ℂ:=Real.sqrt (ρ*(1-ρ))
  let z:ℂ:=1-2*(ρ:ℂ)
  refine ⟨(32*ENNReal.ofReal (‖e‖^2)+8*ENNReal.ofReal (‖z‖^2))*K,by finiteness,?_⟩
  intro u hu hcard hE R p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH
  let U:=fun b n=>actualCenteredCommutator b a H FH hH n (p n) (hp n) (hb n)
  let hU:=fun b n=>actualCenteredCommutator_l2 b a H FH hH hFH n (p n) (hp n) (hb n)
  let L:=fun b n=>actualLowOutputBlock n (r n) (U b n) (hU b n)
  let B:=((∑'n,complexExchangeEnergy n (u n))+∑' X:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) X‖^2))
  have hH0:H 0=0:=by unfold H actualHighTaggedOutput actualHighDegreeOutput;simp
  have hFH0:FH 0=0:=by unfold FH actualDegreeBoundedCutoff;simp [hH0]
  have hL:∀b,(∑'n,homogeneousSqMass n (L b n))≤4*K*B:=by
    intro b
    have he:∀n,L b n=(fun X=>actualDoubleLogPlateauScalar χ1 χ2 γ R (actualVacancyCenteredSourceDegree b n)*actualVacancyLowCenteredHigh b a r j u hu n X-
      actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualVacancyLowCenteredHigh b a r j u hu n) (actualVacancyLowCenteredHigh_l2 b a r j u hu n) X):=by
      intro n
      exact actualVacancyHighLowBlockIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C R hc hC j r hhigh u hu hcard b a n
    simp_rw [he]
    have hsum:=ENNReal.tsum_le_tsum (fun n=>actualDegreeScalarMinusCutoffMassBound n _
      (actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ R (actualVacancyCenteredSourceDegree b n)) (p n) (hp n) (hb n) (actualVacancyLowCenteredHigh b a r j u hu n) (actualVacancyLowCenteredHigh_l2 b a r j u hu n))
    rw [ENNReal.tsum_mul_left] at hsum
    exact hsum.trans ((mul_le_mul_left' (hKb u hu hcard hE b) 4).trans_eq (by ring))
  have hmain:(∑'n,homogeneousSqMass n (actualLowOutputBlock n (r n) (fun B=>MFH n B-FMH n B) (actualL2_sub _ _ (hMFH n) (hFMH n))))≤
      4*ENNReal.ofReal (‖e‖^2)*((∑'n,homogeneousSqMass n (L .raise n))+(∑'n,homogeneousSqMass n (L .lower n)))+
        2*ENNReal.ofReal (‖z‖^2)*(∑'n,homogeneousSqMass n (L .number n)):=by
    rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro n
    have he: (fun B=>MFH n B-FMH n B)=(fun X=>((-e)*U .raise n X-e*U .lower n X)-z*U .number n X):=
      actualVacancyCommutatorBlocks ρ a H FH hH hFH hH0 hFH0 n (p n) (hp n) (hb n) rfl
    have hh:∀(f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),f=g→actualLowOutputBlock n (r n) f hf=actualLowOutputBlock n (r n) g hg:=by intro f g hf hg h;subst g;rfl
    rw [hh _ _ (actualL2_sub _ _ (hMFH n) (hFMH n)) (actualL2_sub _ _ (actualL2_sub _ _
      (actualL2_scale (-e) _ (hU .raise n)) (actualL2_scale e _ (hU .lower n))) (actualL2_scale z _ (hU .number n))) he]
    exact actualLowOutputThreeBlockMass n (r n) e z _ _ _ (hU .raise n) (hU .lower n) (hU .number n)
  exact hmain.trans ((add_le_add (mul_le_mul_left' (add_le_add (hL .raise) (hL .lower)) _) (mul_le_mul_left' (hL .number) _)).trans_eq (by ring))

#print axioms actualDegreeScalarMinusCutoffMassBound
#print axioms actualVacancyHighLowUniformBound
end
end ASEPTwoPin
