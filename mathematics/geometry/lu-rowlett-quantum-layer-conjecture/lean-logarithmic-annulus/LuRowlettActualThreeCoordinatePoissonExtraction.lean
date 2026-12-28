import LuRowlettActualPoissonStrongTransfer
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Actual simultaneous three-coordinate Poisson correction, weak Hilbert
extraction, smooth Weyl recovery, and strong local H¹ convergence back to the
original weak fields. Only bounded actual H¹ pairs and the vanishing actual
annular dual test estimate are input. -/
theorem actualThreeCoordinatePoissonExtraction (Y:ℕ→Fin 3→AnnularScalarL2) (V:ℕ→Fin 3→AnnularGradientL2)
    (M:ℝ) (hM:∀ n i,‖Y n i‖+‖V n i‖≤M)
    (hweak:∀ n i (T:AnnularSmoothTest),⟪Y n i,T.grad.1⟫_ℝ= -⟪(V n i).1,T.value⟫_ℝ ∧
      ⟪Y n i,T.grad.2⟫_ℝ= -⟪(V n i).2,T.value⟫_ℝ)
    (hsmall:∀ i ε,0<ε→∀ᶠ n in atTop,∀ T:AnnularSmoothTest,|⟪V n i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy) :
    ∃ (φ:ℕ→ℕ) (W:Fin 3→ℂ→ℝ) (Y₀:Fin 3→AnnularScalarL2) (V₀:Fin 3→AnnularGradientL2),
      StrictMono φ ∧
      (∀ i,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (W i) annulus) ∧
      (∀ i,HarmonicOnNhd (W i) annulus) ∧
      (∀ i,W i=ᶠ[ae annulusMeasure] (fun w=>Y₀ i w) ∧
        (fun w=>(V₀ i).1 w)=ᶠ[ae annulusMeasure] complexPartial (W i) 1 ∧
        (fun w=>(V₀ i).2 w)=ᶠ[ae annulusMeasure] complexPartial (W i) Complex.I) ∧
      (∀ a R,0<R→closedBall a (8*R)⊆annulus→∀ i,
        Tendsto (fun n=>∫ w in ball a R,‖Y (φ n) i w-W i w‖^2) atTop (𝓝 0) ∧
        Tendsto (fun n=>∫ w in ball a R,‖(V (φ n) i).1 w-complexPartial (W i) 1 w‖^2) atTop (𝓝 0) ∧
        Tendsto (fun n=>∫ w in ball a R,‖(V (φ n) i).2 w-complexPartial (W i) Complex.I w‖^2) atTop (𝓝 0)) := by
  let Yr:=fun n i=>Y n i-poissonCorrectionValue (V n i)
  let Vr:=fun n i=>V n i-poissonGradientCorrection (V n i)
  have hR:∀ i, (Tendsto (fun n=>poissonCorrectionValue (V n i)) atTop (𝓝 0)) ∧
    (Tendsto (fun n=>poissonGradientCorrection (V n i)) atTop (𝓝 0)) ∧
    (∀ n (T:AnnularSmoothTest),⟪Yr n i,T.grad.1⟫_ℝ= -⟪(Vr n i).1,T.value⟫_ℝ ∧
      ⟪Yr n i,T.grad.2⟫_ℝ= -⟪(Vr n i).2,T.value⟫_ℝ ∧ ⟪Vr n i,T.grad⟫_ℝ=0):=
    fun i=>actualPoissonHarmonicRemainder (fun n=>Y n i) (fun n=>V n i) (fun n T=>hweak n i T) (hsmall i)
  have hRw:∀ n i (T:AnnularSmoothTest),⟪Yr n i,T.grad.1⟫_ℝ= -⟪(Vr n i).1,T.value⟫_ℝ ∧
      ⟪Yr n i,T.grad.2⟫_ℝ= -⟪(Vr n i).2,T.value⟫_ℝ:=fun n i T=>⟨((hR i).2.2 n T).1,((hR i).2.2 n T).2.1⟩
  have hRo:∀ n i (T:AnnularSmoothTest),⟪Vr n i,T.grad⟫_ℝ=0:=fun n i T=>((hR i).2.2 n T).2.2
  let C:ℝ:=‖closedAnnularTestGradients.starProjection‖
  let D:ℝ:=‖closedGradientValueCLM‖
  have hM0:0≤M:=(add_nonneg (norm_nonneg (Y 0 0)) (norm_nonneg (V 0 0))).trans (hM 0 0)
  let Mr:=M+D*C*M+C*M
  have hMr:∀ n i,‖Yr n i‖+‖Vr n i‖≤Mr:=by
    intro n i
    have hV:‖V n i‖≤M:=by linarith [hM n i,norm_nonneg (Y n i)]
    have hC:=actualPoissonCorrectionGlobalBound (V n i)
    calc
      _≤‖Y n i‖+‖poissonCorrectionValue (V n i)‖+(‖V n i‖+‖poissonGradientCorrection (V n i)‖):=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _≤Mr:=by
        have h1:=hC.1.trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
        have h2:=hC.2.trans (mul_le_mul_of_nonneg_left hV (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        change ‖poissonGradientCorrection (V n i)‖≤C*M at h1
        change ‖poissonCorrectionValue (V n i)‖≤D*C*M at h2
        unfold Mr;linarith [hM n i]
  obtain ⟨φ,Y₀,V₀,hφ,hY₀,hV₀,hW₀,hO₀⟩:=actualThreeCoordinateWeakHarmonicSubsequence Yr Vr Mr hMr hRw hRo
  have hWloc:∀ n i,∃ W:ℂ→ℝ,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W annulus ∧
      HarmonicOnNhd W annulus ∧ W=ᶠ[ae annulusMeasure] (fun w=>Yr n i w) ∧
      (fun w=>(Vr n i).1 w)=ᶠ[ae annulusMeasure] complexPartial W 1 ∧
      (fun w=>(Vr n i).2 w)=ᶠ[ae annulusMeasure] complexPartial W Complex.I:=fun n i=>
    actualGlobalWeylWithGradient (Yr n i) (Vr n i) (hRw n i) (hRo n i)
  choose F hFs hFh hFe hFx hFy using hWloc
  have hWlim:∀ i,∃ W:ℂ→ℝ,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W annulus ∧
      HarmonicOnNhd W annulus ∧ W=ᶠ[ae annulusMeasure] (fun w=>Y₀ i w) ∧
      (fun w=>(V₀ i).1 w)=ᶠ[ae annulusMeasure] complexPartial W 1 ∧
      (fun w=>(V₀ i).2 w)=ᶠ[ae annulusMeasure] complexPartial W Complex.I:=fun i=>
    actualGlobalWeylWithGradient (Y₀ i) (V₀ i) (hW₀ i) (hO₀ i)
  choose W hWs hWh hWe hWx hWy using hWlim
  refine ⟨φ,W,Y₀,V₀,hφ,hWs,hWh,fun i=>⟨hWe i,hWx i,hWy i⟩,?_⟩
  intro a R hR0 hA i
  have hU:ball a R⊆annulus:=ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hA)
  have hT:=actualHarmonicStrongLocal (fun n=>Yr (φ n) i) (fun n=>Vr (φ n) i) (Y₀ i) (V₀ i) Mr
    (fun n=>by linarith [hMr (φ n) i,norm_nonneg (Vr (φ n) i)]) (hY₀ i)
    (fun n=>hRw (φ n) i) (fun n=>hRo (φ n) i) (hW₀ i) (hO₀ i)
    (fun n=>F (φ n) i) (W i) (fun n=>hFs (φ n) i) (hWs i) (fun n=>hFe (φ n) i) (hWe i)
    a R hR0 hA
  have hWm:MemLp (W i) 2 (volume.restrict (ball a R)):=
    MemLp.ae_eq (show (fun w=>Y₀ i w)=ᶠ[ae (volume.restrict (ball a R))] W i from ae_restrict_of_ae_restrict_of_subset hU (hWe i).symm)
      ((Lp.memLp (Y₀ i)).mono_measure (Measure.restrict_mono hU le_rfl))
  have hX:MemLp (complexPartial (W i) 1) 2 (volume.restrict (ball a R)):=
    MemLp.ae_eq (show (fun w=>(V₀ i).1 w)=ᶠ[ae (volume.restrict (ball a R))] complexPartial (W i) 1 from ae_restrict_of_ae_restrict_of_subset hU (hWx i))
      ((Lp.memLp (V₀ i).1).mono_measure (Measure.restrict_mono hU le_rfl))
  have hY:MemLp (complexPartial (W i) Complex.I) 2 (volume.restrict (ball a R)):=
    MemLp.ae_eq (show (fun w=>(V₀ i).2 w)=ᶠ[ae (volume.restrict (ball a R))] complexPartial (W i) Complex.I from ae_restrict_of_ae_restrict_of_subset hU (hWy i))
      ((Lp.memLp (V₀ i).2).mono_measure (Measure.restrict_mono hU le_rfl))
  have h1:∀ n,(∫ w in ball a R,‖Yr (φ n) i w-W i w‖^2)=∫ w in ball a R,‖F (φ n) i w-W i w‖^2:=by
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU (hFe (φ n) i)] with w hw
    rw [hw]
  have h2:∀ n,(∫ w in ball a R,‖(Vr (φ n) i).1 w-complexPartial (W i) 1 w‖^2)=
      ∫ w in ball a R,‖complexPartial (F (φ n) i) 1 w-complexPartial (W i) 1 w‖^2:=by
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU (hFx (φ n) i)] with w hw
    rw [hw]
  have h3:∀ n,(∫ w in ball a R,‖(Vr (φ n) i).2 w-complexPartial (W i) Complex.I w‖^2)=
      ∫ w in ball a R,‖complexPartial (F (φ n) i) Complex.I w-complexPartial (W i) Complex.I w‖^2:=by
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU (hFy (φ n) i)] with w hw
    rw [hw]
  have hC:=actualCorrectionCoordinateVanishing (fun n=>V n i) (hsmall i)
  refine ⟨actualCorrectionTransferStrongL2 (fun n=>Y (φ n) i) (fun n=>poissonCorrectionValue (V (φ n) i)) (W i) _ hU hWm
    ((hR i).1.comp hφ.tendsto_atTop) ?_,?_,?_⟩
  · change Tendsto (fun n=>∫ w in ball a R,‖Yr (φ n) i w-W i w‖^2) atTop (𝓝 0)
    simp_rw [h1];exact hT.1
  · refine actualCorrectionTransferStrongL2 (fun n=>(V (φ n) i).1) (fun n=>(poissonGradientCorrection (V (φ n) i)).1)
      (complexPartial (W i) 1) _ hU hX (hC.1.comp hφ.tendsto_atTop) ?_
    change Tendsto (fun n=>∫ w in ball a R,‖(Vr (φ n) i).1 w-complexPartial (W i) 1 w‖^2) atTop (𝓝 0)
    simp_rw [h2];exact hT.2 1
  · refine actualCorrectionTransferStrongL2 (fun n=>(V (φ n) i).2) (fun n=>(poissonGradientCorrection (V (φ n) i)).2)
      (complexPartial (W i) Complex.I) _ hU hY (hC.2.comp hφ.tendsto_atTop) ?_
    change Tendsto (fun n=>∫ w in ball a R,‖(Vr (φ n) i).2 w-complexPartial (W i) Complex.I w‖^2) atTop (𝓝 0)
    simp_rw [h3];exact hT.2 Complex.I

#print axioms actualThreeCoordinatePoissonExtraction
end
end LuRowlettLogPotential
