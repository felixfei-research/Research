import ASEPActualCutoffDegreeRestriction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualPackedVacancyCommutatorDegreeMass (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (v:GlobalCloudL2)
    (V:ℕ→Finset Site→ℂ) (hV:∀n,Summable fun B=>‖V n B‖^2)
    (ha:∀n B,B.card=n→V n B=v B):
    let FV:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (V n) (hV n)
    let MV:=fun n=>actualVacancyDegreeOutput ρ a V n
    let hMV:=fun n=>actualVacancyDegreeOutput_l2 ρ a V hV n
    let MFV:=fun n=>actualVacancyDegreeOutput ρ a FV n
    let FMV:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (MV n) (hMV n)
    (∑'n,homogeneousSqMass n (fun B=>MFV n B-FMV n B))=
      ENNReal.ofReal (‖actualVacancyPackedLp ρ hρ hρ1 a (actualPackedCutoffLp p hp hb v)-
        actualPackedCutoffLp p hp hb (actualVacancyPackedLp ρ hρ hρ1 a v)‖^2):=by
  intro FV MV hMV MFV FMV
  let Fv:=actualPackedCutoffLp p hp hb v
  let Mv:=actualVacancyPackedLp ρ hρ hρ1 a v
  let MFv:=actualVacancyPackedLp ρ hρ hρ1 a Fv
  let FMv:=actualPackedCutoffLp p hp hb Mv
  have hFV:∀n B,B.card=n→FV n B=Fv B:=by
    intro n B h
    subst n
    rw [actualPackedCutoffLpCoe p hp hb v B]
    exact actualDegreeCutoffAgree _ _ _ _ _ _ _ _ (ha B.card) B rfl
  have hMV':∀n B,B.card=n→MV n B=Mv B:=by
    intro n B h
    exact actualPackedVacancyDegree_agree ρ a V v ha n B h
  have hMFV:∀n B,B.card=n→MFV n B=MFv B:=by
    intro n B h
    exact actualPackedVacancyDegree_agree ρ a FV Fv hFV n B h
  have hFMV:∀n B,B.card=n→FMV n B=FMv B:=by
    intro n B h
    subst n
    rw [actualPackedCutoffLpCoe p hp hb Mv B]
    exact actualDegreeCutoffAgree _ _ _ _ _ _ _ _ (hMV' B.card) B rfl
  change (∑'n,homogeneousSqMass n (fun B=>MFV n B-FMV n B))=ENNReal.ofReal (‖MFv-FMv‖^2)
  rw [actualGlobalCloudL2_mass,←actualHomogeneousMassDisintegration]
  apply tsum_congr
  intro n
  unfold homogeneousSqMass
  apply tsum_congr
  intro B
  split_ifs with h
  · change ENNReal.ofReal (‖MFV n B-FMV n B‖^2)=_
    rw [hMFV n B h,hFMV n B h]
    rfl
  · rfl

theorem actualVacancyLowInputDegreeStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let V:=actualLowTaggedDegree r j u hu
    let hV:=actualLowTaggedDegree_l2 r j u hu
    let FV:=fun i m=>actualDegreeBoundedCutoff m (p i m) (hp i m) (hb i m) (V m) (hV m)
    let MV:=fun n=>actualVacancyDegreeOutput ρ a V n
    let hMV:=fun n=>actualVacancyDegreeOutput_l2 ρ a V hV n
    let MFV:=fun i n=>actualVacancyDegreeOutput ρ a (FV i) n
    let FMV:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MV n) (hMV n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (fun B=>MFV i n B-FMV i n B)) atTop (𝓝 0):=by
  intro p hp hb V hV FV MV hMV MFV FMV
  let hL:=actualGlobalLowTaggedL2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail
  let v:=actualGlobalLowTaggedLp r j u hu hL
  have ha:∀n B,B.card=n→V n B=v B:=actualLowTaggedPack_agree r j u hu
  have ht:=actualVacancyDoubleLogLowInputCommutatorStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C ρ hρ0 hρ.le a v
  have hh:∀i,(∑'n,homogeneousSqMass n (fun B=>MFV i n B-FMV i n B))=
    ENNReal.ofReal (‖actualVacancyPackedLp ρ hρ0 hρ.le a (actualPackedCutoffLp (p i) (hp i) (hb i) v)-
      actualPackedCutoffLp (p i) (hp i) (hb i) (actualVacancyPackedLp ρ hρ0 hρ.le a v)‖^2):=
    fun i=>actualPackedVacancyCommutatorDegreeMass (p i) (hp i) (hb i) ρ hρ0 hρ.le a v V hV ha
  simp_rw [hh]
  have htop := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.norm.pow 2)
  change Tendsto (fun i=>ENNReal.ofReal (‖actualVacancyPackedLp ρ hρ0 hρ.le a (actualPackedCutoffLp (p i) (hp i) (hb i) v)-actualPackedCutoffLp (p i) (hp i) (hb i) (actualVacancyPackedLp ρ hρ0 hρ.le a v)‖^2)) atTop (𝓝 0)
  simpa only [Function.comp_apply, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero] using htop

#print axioms actualPackedVacancyCommutatorDegreeMass
#print axioms actualVacancyLowInputDegreeStrong
end
end ASEPTwoPin
