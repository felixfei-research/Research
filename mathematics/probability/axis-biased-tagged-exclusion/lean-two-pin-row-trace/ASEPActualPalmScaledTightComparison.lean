import ASEPActualPalmScaledModulusTightness
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmScaledModulusTightTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:ℕ→NNReal→Ω→ℝ) (T:ℕ→NNReal)
    (hY:actualPalmScaledModulusTight μ Y T)
    (hDiff:∀ε:ℝ,0<ε→Tendsto (fun n=>μ (actualPalmScaledPathDifferenceEvent (X n) (Y n) (T n) ε)) atTop (𝓝 0)):
    actualPalmScaledModulusTight μ X T:=by
  intro ε hε ζ hζ
  by_cases htop:ζ=⊤
  · exact ⟨1,by decide,fun m hm=>Eventually.of_forall fun _=>htop ▸ le_top⟩
  have hz:0<ζ/2:=ENNReal.div_pos hζ.ne' (by norm_num)
  obtain ⟨m,hm,H⟩:=hY (ε/2) (by positivity) (ζ/2) hz
  have H':∀ᶠn:ℕ in atTop,μ (actualPalmScaledPathDifferenceEvent (X n) (Y n) (T n) (ε/4))≤ζ/2:=
    ENNReal.tendsto_nhds_zero.mp (hDiff (ε/4) (by positivity)) _ hz
  refine ⟨m,hm,?_⟩
  intro k hk
  filter_upwards [H k hk,H'] with n h1 h2
  exact (actualPalmScaledGridModulusTransfer μ (X n) (Y n) (T n) k ε).trans
    ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ζ))

theorem actualPalmScaledTightComparison {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:ℕ→NNReal→Ω→ℝ) (T:ℕ→NNReal) (hT:∀n,0<T n)
    (hX:actualPalmScaledModulusTight μ X T) (hY:actualPalmScaledModulusTight μ Y T)
    (hFixed:∀m:ℕ,∀j:Fin m,∀ε:ℝ,0<ε→
      Tendsto (fun n=>μ {a|ε*Real.sqrt (T n:ℝ)<
        |X n ((j.val:NNReal)*(T n/(m:NNReal))) a-Y n ((j.val:NNReal)*(T n/(m:NNReal))) a|}) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→Tendsto (fun n=>μ (actualPalmScaledPathDifferenceEvent (X n) (Y n) (T n) ε)) atTop (𝓝 0):=by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases htop:ζ=⊤
  · exact Eventually.of_forall fun _=>htop ▸ le_top
  have hz:0<ζ/3:=ENNReal.div_pos hζ.ne' (by norm_num)
  obtain ⟨a,ha,hA⟩:=hX (ε/3) (by positivity) (ζ/3) hz
  obtain ⟨b,hb,hB⟩:=hY (ε/3) (by positivity) (ζ/3) hz
  let m:=max a b
  have hm:0<m:=ha.trans_le (le_max_left _ _)
  let F:=fun j:Fin m=>fun n=>μ {a|ε/3*Real.sqrt (T n:ℝ)<
      |X n ((j.val:NNReal)*(T n/(m:NNReal))) a-Y n ((j.val:NNReal)*(T n/(m:NNReal))) a|}
  have hL:Tendsto (fun n=>∑ j:Fin m,F j n) atTop (𝓝 0):=by
    simpa using (tendsto_finset_sum (s:=Finset.univ) (fun j _=>hFixed m j (ε/3) (by positivity)))
  have hL':∀ᶠn:ℕ in atTop,(∑j:Fin m,F j n)≤ζ/3:=ENNReal.tendsto_nhds_zero.mp hL _ hz
  filter_upwards [hL',hA m (le_max_left _ _),hB m (le_max_right _ _)] with n h0 h1 h2
  apply (actualPalmScaledGridComparison μ (X n) (Y n) (T n) (hT n) m hm ε).trans
  apply ((add_le_add (add_le_add h0 h1) h2)).trans
  rw [←two_mul,←add_one_mul]
  rw [show (2:ENNReal)+1=3 by norm_num,mul_comm,ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

#print axioms actualPalmScaledModulusTightTransfer
#print axioms actualPalmScaledTightComparison
end
end ASEPTwoPin
