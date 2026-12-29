import ASEPActualPalmOneSidedKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 9000000

theorem actualPalmMassScaledNormSq (lam:ℝ) (hlam:0≤lam) (f:GlobalCloudL2):
    ‖((Real.sqrt lam:ℂ) • f:GlobalCloudL2)‖^2=lam*‖f‖^2:=by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hlam]

theorem actualPalmMassScaledTendstoZero (f:ℝ→GlobalCloudL2)
    (h:Tendsto (fun lam=>lam*‖f lam‖^2) (nhdsWithin (0:ℝ) (Ioi 0)) (𝓝 0)):
    Tendsto (fun lam=>((Real.sqrt lam:ℂ) • f lam:GlobalCloudL2)) (nhdsWithin 0 (Ioi 0)) (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H:=h (Iio_mem_nhds (sq_pos_of_pos hε))
  filter_upwards [H,show ∀ᶠlam:ℝ in nhdsWithin (0:ℝ) (Ioi 0),0<lam from self_mem_nhdsWithin] with lam hL hp
  rw [dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [actualPalmMassScaledNormSq lam hp.le]
  exact hL

theorem actualPalmTaggedDriftFullKV (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃u:ActualPalmArrowL2,
      let f:=actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedDriftCloud ρ p k)
      let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
      Tendsto (fun lam=>lam*‖(f lam).1.1‖^2) (nhdsWithin 0 (Ioi 0)) (𝓝 0)∧
      Tendsto (fun lam=>G (f lam)) (nhdsWithin 0 (Ioi 0)) (𝓝 u):=by
  let L:=nhdsWithin (0:ℝ) (Ioi 0)
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let f:=actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedDriftCloud ρ p k)
  let a:=fun lam=>actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k) lam
  let b:=actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)
  let c:ℝ→(actualPalmCylinderGraph ρ p).topologicalClosure:=fun lam=>⟨(actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k),actualPalmTaggedCorrectorGraphPair ρ hρ hρ1 p hp hpos lam k⟩
  obtain ⟨u,hbmass,hbgrad⟩:=actualPalmTaggedResidualFixedSourceKV ρ hρ hρ1 p hp hpos hx hy k hv
  let w:=actualPalmCorrectorArrowGradientLimit ρ hρ hρ1 p hp hpos k hv
  have hcgrad:Tendsto (fun lam=>G (c lam)) L (𝓝 w):=actualPalmCorrectorArrowGradientStrongLimit ρ hρ hρ1 p hp hpos k hv
  have hcmass0:=actualPalmTaggedCorrectorCloudMassLimit ρ hρ p k hv
  have hcmass:Tendsto (fun lam=>lam*‖(c lam).1.1‖^2) L (𝓝 0):=by
    have H:=ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp hcmass0
    rw [ENNReal.toReal_zero] at H
    apply H.congr'
    filter_upwards [show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam hlam
    exact ENNReal.toReal_ofReal (mul_nonneg hlam.le (sq_nonneg _))
  have hMass(ε:ℝ)(hε:0<ε):∀ᶠlam in L,actualPalmGraphMassEnergy lam (a lam-b lam).1≤ε^2:=by
    filter_upwards [actualPalmResidualToFixedSourceResolventUniformApproximation ρ hρ hρ1 p hp hpos hx hy k hv ε hε,
      show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam H hlam
    simpa [a,b,actualPalmPhysicalResolventGraphAllMass,hlam] using H lam hlam
  have hDgrad:Tendsto (fun lam=>G (a lam-b lam)) L (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hMass (ε/2) (by positivity),show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam H hlam
    rw [dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    have he:=actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (a lam-b lam).1 (a lam-b lam).2
    change ‖G (a lam-b lam)‖^2=2*actualPalmGraphEnergy (a lam-b lam).1 at he
    rw [he]
    unfold actualPalmGraphMassEnergy at H
    nlinarith [mul_nonneg hlam.le (sq_nonneg ‖(a lam-b lam).1.1‖)]
  have hDmass:Tendsto (fun lam=>((Real.sqrt lam:ℂ) • (a lam-b lam).1.1:GlobalCloudL2)) L (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hMass (ε/2) (by positivity),show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam H hlam
    rw [dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    rw [actualPalmMassScaledNormSq lam hlam.le]
    unfold actualPalmGraphMassEnergy at H
    nlinarith [actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (a lam-b lam).1 (a lam-b lam).2]
  have hEq:∀ᶠlam in L,f lam=c lam+a lam:=by
    filter_upwards [show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam hlam
    apply Subtype.ext
    simpa [f,c,a,actualPalmPhysicalResolventGraphAllMass,hlam] using actualPalmPhysicalDriftResolventSplit ρ hρ hρ1 p hp hpos lam hlam k
  have hGsum:Tendsto (fun lam=>G (f lam)) L (𝓝 (w+u.1)):=by
    have H: Tendsto (fun lam=>G (c lam)+G (b lam)+G (a lam-b lam)) L (𝓝 (w+u.1+0)):=(hcgrad.add hbgrad).add hDgrad
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hEq] with lam H
    rw [H,map_add,map_sub]
    abel
  have hMsum:Tendsto (fun lam=>((Real.sqrt lam:ℂ) • (f lam).1.1:GlobalCloudL2)) L (𝓝 0):=by
    have H:= (actualPalmMassScaledTendstoZero (fun lam=>(c lam).1.1) hcmass).add (actualPalmMassScaledTendstoZero (fun lam=>(b lam).1.1) hbmass) |>.add hDmass
    simp only [add_zero] at H
    apply H.congr'
    filter_upwards [hEq] with lam H
    rw [H]
    change (Real.sqrt lam:ℂ) • (c lam).1.1+(Real.sqrt lam:ℂ) • (b lam).1.1+(Real.sqrt lam:ℂ) • ((a lam).1.1-(b lam).1.1)=(Real.sqrt lam:ℂ) • ((c lam).1.1+(a lam).1.1)
    rw [smul_sub,smul_add]
    abel
  refine ⟨w+u.1,?_,hGsum⟩
  have H:=hMsum.norm.pow 2
  simp only [norm_zero,zero_pow (by norm_num:2≠0)] at H
  apply H.congr'
  filter_upwards [show ∀ᶠlam:ℝ in L,0<lam from self_mem_nhdsWithin] with lam hlam
  exact actualPalmMassScaledNormSq lam hlam.le _
#print axioms actualPalmMassScaledNormSq
#print axioms actualPalmMassScaledTendstoZero
#print axioms actualPalmTaggedDriftFullKV
end
end ASEPTwoPin
