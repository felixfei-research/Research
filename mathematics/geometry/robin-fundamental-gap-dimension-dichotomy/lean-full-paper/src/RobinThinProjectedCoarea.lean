import RobinThinSliceReadoutBound
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
def thinSliceSurfaceReadout (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (F : Point (k+3)→ℝ) (x : ℝ) : ℝ :=
  if hx : |x|<D/2 then
    ∫ y,F (axialJoin (k+1) x y) ∂surfaceMeasure (⟨thinSliceRegion k D ε x hD hε hx 0,0,thin_slice_origin k hD hε hx 0⟩ : CenteredRegion (k+2))
  else 0
theorem thin_projected_coarea (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε)
    {F : Point (k+3)→ℝ} (hF : Continuous F) :
    (∫ θ : Sphere (k+3),projectedRadialWeight (thinPhysicalRegion k D ε hD hε) (tailEmbed (k+1)) θ*
      F (radialRadius (thinPhysicalRegion k D ε hD hε) 0 θ•θ.val) ∂sphereMeasure (k+3)) =
      ∫ x,thinSliceSurfaceReadout k D ε hD hε F x := by
  let K:=thinPhysicalRegion k D ε hD hε
  let f := thinProjectedSliceReadout k D ε
  let g := thinSliceSurfaceReadout k D ε hD hε F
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
  have HDCT : Tendsto (fun t=>∫ x,(f t F x-f 0 F x)/t) (𝓝[>](0:ℝ)) (𝓝 (∫ x,g x)) := by
    apply tendsto_integral_filter_of_dominated_convergence ((thinAxialInterval D).indicator (fun _=>C))
    · exact Eventually.of_forall fun t=>(hI t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht h1
      exact ae_of_all _ (hBound t ⟨ht,h1.le⟩)
    · exact hdom
    · exact ae_of_all _ hpt
  have h0 : (thinProjectedExpansion k D ε hD hε 0).carrier=K.carrier := by
    change expandedWallSet _ _ _ 0=thinPhysicalSet k D ε
    rw [thin_physical_wall_eq k hD hε]
    simp [expandedWallSet]
  have HP := projected_wall_volume_derivative K (thin_physical_origin k hD hε) (by omega)
    (thinPhysicalWall k D ε) (RobinSmoothing.thinWallOffset k D ε) (thin_physical_wall_offset_pos k hD hε)
    (thin_physical_wall_eq k hD hε) (tailEmbed (k+1)) hF
  have H' : Tendsto (fun t : ℝ=>∫ x,(f t F x-f 0 F x)/t) (𝓝[>](0:ℝ))
      (𝓝 (∫ θ : Sphere (k+3),projectedRadialWeight K (tailEmbed (k+1)) θ*F (radialRadius K 0 θ•θ.val) ∂sphereMeasure (k+3))) := by
    apply HP.congr'
    filter_upwards with t
    change ((∫ z in (thinProjectedExpansion k D ε hD hε t).carrier,F z)-(∫ z in K.carrier,F z))/t=_
    rw [←h0,(thin_expansion_fubini k hD hε t hF).2,(thin_expansion_fubini k hD hε 0 hF).2,
      ←integral_sub (thin_expansion_fubini k hD hε t hF).1 (thin_expansion_fubini k hD hε 0 hF).1,←integral_div]
  exact tendsto_nhds_unique H' HDCT
#print axioms thin_projected_coarea
end RobinFull
