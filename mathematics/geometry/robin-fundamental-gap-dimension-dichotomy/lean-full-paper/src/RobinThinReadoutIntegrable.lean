import RobinThinProjectedCoarea
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 900000
theorem thin_slice_surface_readout_integrable (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) :
    Integrable (thinSliceSurfaceReadout k D ε hD hε F) := by
  let f:=thinProjectedSliceReadout k D ε
  let g:=thinSliceSurfaceReadout k D ε hD hε F
  obtain ⟨C,hC,hBound⟩:=thin_slice_readout_diff_uniform k hD hε hF
  have hI (t : ℝ) : Integrable (fun x=>(f t F x-f 0 F x)/t) :=
    (((thin_expansion_fubini k hD hε t hF).1.sub (thin_expansion_fubini k hD hε 0 hF).1).div_const t)
  have hdom : Integrable ((thinAxialInterval D).indicator (fun _=>C)) := by
    have he : thinAxialInterval D=Ioo (-D/2) (D/2) := by ext x; simp [thinAxialInterval,abs_lt,neg_div]
    rw [he,integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hpt : ∀ x : ℝ,Tendsto (fun t=>(f t F x-f 0 F x)/t) (𝓝[>](0:ℝ)) (𝓝 (g x)) := by
    intro x
    by_cases hx : |x|<D/2
    · dsimp [g,thinSliceSurfaceReadout]
      rw [dif_pos hx]
      have H:=thin_slice_weighted_derivative k hD hε hx (F:=fun y=>F (axialJoin (k+1) x y))
        (hF.comp (continuous_const.add (tailEmbed (k+1)).continuous))
      apply H.congr'
      filter_upwards with t
      dsimp [f]
      rw [thin_slice_readout_inside k hD hε hx t,thin_slice_readout_inside k hD hε hx 0]
    · dsimp [g,thinSliceSurfaceReadout]
      rw [dif_neg hx]
      have hx' : x∉thinAxialInterval D:=hx
      apply tendsto_const_nhds.congr'
      filter_upwards with t
      simp [f,thinProjectedSliceReadout,indicator_of_notMem hx']
  have hm : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>](0:ℝ)) (fun t=>(hI t).aestronglyMeasurable) (ae_of_all _ hpt)
  apply hdom.mono' hm
  filter_upwards with x
  apply le_of_tendsto ((hpt x).norm)
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht h1
  exact hBound t ⟨ht,h1.le⟩ x
#print axioms thin_slice_surface_readout_integrable
end RobinFull
