import ASEPActualVacancyFullLowAssembly
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualVacancyFullLowStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let H:=actualHighTaggedOutput r j u hu
    let hH:=actualHighTaggedOutput_l2 r j u hu
    let FH:=fun i m=>actualDegreeBoundedCutoff m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let hFH:=fun i m=>actualDegreeBoundedCutoffL2 m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let MH:=fun n=>actualVacancyDegreeOutput ρ a H n
    let hMH:=fun n=>actualVacancyDegreeOutput_l2 ρ a H hH n
    let MFH:=fun i n=>actualVacancyDegreeOutput ρ a (FH i) n
    let hMFH:=fun i n=>actualVacancyDegreeOutput_l2 ρ a (FH i) (hFH i) n
    let FMH:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    let hFMH:=fun i n=>actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualLowOutputBlock n (r n) (fun B=>MFH i n B-FMH i n B) (actualL2_sub _ _ (hMFH i n) (hFMH i n)))) atTop (𝓝 0):=by
  intro p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH
  let U:=fun b i n=>actualCenteredCommutator b a H (FH i) hH n (p i n) (hp i n) (hb i n)
  let hU:=fun b i n=>actualCenteredCommutator_l2 b a H (FH i) hH (hFH i) n (p i n) (hp i n) (hb i n)
  let L:=fun b i n=>actualLowOutputBlock n (r n) (U b i n) (hU b i n)
  let A:=fun b i=>∑'n,homogeneousSqMass n (L b i n)
  let e:ℂ:=Real.sqrt (ρ*(1-ρ))
  let z:ℂ:=1-2*(ρ:ℂ)
  have hH0:H 0=0:=by unfold H actualHighTaggedOutput actualHighDegreeOutput;simp
  have hFH0:∀i,FH i 0=0:=by intro i;unfold FH actualDegreeBoundedCutoff;simp [hH0]
  have hLim:∀b,Tendsto (A b) atTop (𝓝 0):=by
    intro b
    exact actualVacancyHighLowActualCommutatorStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail hhigh b
  have h1':Tendsto (fun i=>4*ENNReal.ofReal (‖e‖^2)*(A .raise i+A .lower i)) atTop (𝓝 0):=by
    have hh: Tendsto (fun i=>A .raise i+A .lower i) atTop (𝓝 0):=by simpa using (hLim .raise).add (hLim .lower)
    simpa only [mul_zero] using ENNReal.Tendsto.mul (b:=0) (a:=4*ENNReal.ofReal (‖e‖^2)) tendsto_const_nhds (Or.inr (by simp)) hh (Or.inr (by finiteness))
  have h2':Tendsto (fun i=>2*ENNReal.ofReal (‖z‖^2)*A .number i) atTop (𝓝 0):=by
    simpa only [mul_zero] using ENNReal.Tendsto.mul (b:=0) (a:=2*ENNReal.ofReal (‖z‖^2)) tendsto_const_nhds (Or.inr (by simp)) (hLim .number) (Or.inr (by finiteness))
  have ht:Tendsto (fun i=>4*ENNReal.ofReal (‖e‖^2)*(A .raise i+A .lower i)+2*ENNReal.ofReal (‖z‖^2)*A .number i) atTop (𝓝 0):=by
    simpa using h1'.add h2'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>zero_le _)
  intro i
  dsimp only
  unfold A
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  have he: (fun B=>MFH i n B-FMH i n B)=(fun X=>((-e)*U .raise i n X-e*U .lower i n X)-z*U .number i n X):=
    actualVacancyCommutatorBlocks ρ a H (FH i) hH (hFH i) hH0 (hFH0 i) n (p i n) (hp i n) (hb i n) rfl
  have hh:∀(f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),f=g→actualLowOutputBlock n (r n) f hf=actualLowOutputBlock n (r n) g hg:=by intro f g hf hg h;subst g;rfl
  rw [hh _ _ (actualL2_sub _ _ (hMFH i n) (hFMH i n)) (actualL2_sub _ _ (actualL2_sub _ _ (actualL2_scale (-e) _ (hU .raise i n)) (actualL2_scale e _ (hU .lower i n))) (actualL2_scale z _ (hU .number i n))) he]
  exact actualLowOutputThreeBlockMass n (r n) e z _ _ _ (hU .raise i n) (hU .lower i n) (hU .number i n)

#print axioms actualVacancyFullLowStrong
end
end ASEPTwoPin
