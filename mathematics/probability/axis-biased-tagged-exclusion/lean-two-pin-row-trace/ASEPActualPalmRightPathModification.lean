import ASEPActualPalmRightPathRegularity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRationalRightSequence (t:ℝ):
    ∃q:ℕ→ℚ,∀n,t<(q n:ℝ)∧(q n:ℝ)<t+1/((n:ℝ)+1):=by
  have H:∀n:ℕ,∃q:ℚ,t<(q:ℝ)∧(q:ℝ)<t+1/((n:ℝ)+1):=fun n=>exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q hq using H
  exact ⟨q,hq⟩

theorem actualPalmVanishingRightMismatch (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:ℝ) (x:Site) (q:ℕ→ℚ)
    (hq:∀n,t<(q n:ℝ)∧(q n:ℝ)<t+1/((n:ℝ)+1)):
    ∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,¬∃N:ℕ,∀n≥N,a (t,x)≠a ((q n:ℝ),x):=by
  obtain ⟨C,hC,H⟩:=actualPalmRealTimeFlipBoundAll ρ hρ hρ1 p hp hpos x
  let μ:=actualPalmRealTimeMeasure ρ hρ hρ1 p hp
  let A:=fun N:ℕ=>{a:ActualPalmRealTimePath|∀n≥N,a (t,x)≠a ((q n:ℝ),x)}
  have hA:∀N,μ (A N)=0:=by
    intro N
    have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal (C*(1/((n:ℝ)+1)))) atTop (𝓝 0):=by
      have h:=(tendsto_const_nhds (x:=C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
      simpa using hh
    apply le_antisymm _ (zero_le _)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    calc
      μ (A N)≤μ (actualPalmRealTimeFlipEvent t (q n:ℝ) x):=measure_mono (fun a ha=>ha n hn)
      _≤ENNReal.ofReal (C*((q n:ℝ)-t)):=H t (q n:ℝ) (hq n).1.le
      _≤ENNReal.ofReal (C*(1/((n:ℝ)+1))):=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [(hq n).2]) hC)
  rw [ae_iff]
  have he:{a:ActualPalmRealTimePath|¬¬∃N:ℕ,∀n≥N,a (t,x)≠a ((q n:ℝ),x)}=⋃N,A N:=by
    ext a;simp [A]
  rw [he]
  exact measure_iUnion_null hA

theorem actualPalmRightValueModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:ℝ) (x:Site):
    ∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,actualPalmRightValue a t x=a (t,x):=by
  obtain ⟨q,hq⟩:=actualPalmRationalRightSequence t
  filter_upwards [actualPalmRatVariationFiniteAE ρ hρ hρ1 p hp hpos,
    actualPalmVanishingRightMismatch ρ hρ hρ1 p hp hpos t x q hq] with a ha hM
  obtain ⟨u,htu,b,hb⟩:=actualPalmRationalRightEventuallyConst a x t (fun N=>ha N x)
  rw [actualPalmRightValueExact a t u x b htu hb]
  by_contra H
  apply hM
  have hE:∀ᶠn:ℕ in atTop,1/((n:ℝ)+1)<u-t:=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.mpr htu))
  obtain ⟨N,hN⟩:=eventually_atTop.1 hE
  refine ⟨N,fun n hn=>?_⟩
  have hqu:(q n:ℝ)<u:=by linarith [(hq n).2,hN n hn]
  rw [hb (q n) (hq n).1 hqu]
  exact Ne.symm H

theorem actualPalmRightConfigModification (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:ℝ):
    ∀ᵐa ∂actualPalmRealTimeMeasure ρ hρ hρ1 p hp,(fun x:Site=>actualPalmRightValue a t x)=(fun x:Site=>a (t,x)):=by
  have h:=ae_all_iff.mpr (actualPalmRightValueModification ρ hρ hρ1 p hp hpos t)
  filter_upwards [h] with a ha
  exact funext ha

#print axioms actualPalmRationalRightSequence
#print axioms actualPalmVanishingRightMismatch
#print axioms actualPalmRightValueModification
#print axioms actualPalmRightConfigModification
end
end ASEPTwoPin
