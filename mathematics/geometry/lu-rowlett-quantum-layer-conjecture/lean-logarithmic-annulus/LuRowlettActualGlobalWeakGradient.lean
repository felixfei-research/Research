import LuRowlettActualLocalWeakGradient
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Global Weyl theorem including the a.e. identity of the actual weak
coordinate gradient fields with the classical derivatives of the smooth
harmonic representative. -/
theorem actualGlobalWeylWithGradient (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0) :
    ∃ W:ℂ→ℝ,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W annulus ∧
      HarmonicOnNhd W annulus ∧ W=ᶠ[ae annulusMeasure] (fun w=>Y w) ∧
      (fun w=>V.1 w)=ᶠ[ae annulusMeasure] complexPartial W 1 ∧
      (fun w=>V.2 w)=ᶠ[ae annulusMeasure] complexPartial W Complex.I := by
  obtain ⟨W,hWs,hWh,hWe⟩:=actualGlobalWeyl Y V hweak horth
  refine ⟨W,hWs,hWh,hWe,?_⟩
  choose R hR hRA using actualAnnulusLocalRadius
  let U:=fun z:annulus=>ball z.val (R z)
  have hU:∀ z,U z⊆annulus:=fun z=>ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [hR z])).trans (hRA z))
  have hUo:∀ z,IsOpen (U z):=fun _=>isOpen_ball
  have hUc:∀ z:annulus,z.val∈U z:=fun z=>mem_ball_self (hR z)
  have hlocal:∀ z:annulus,
      (fun w=>V.1 w)=ᶠ[ae (volume.restrict (U z))] complexPartial W 1 ∧
      (fun w=>V.2 w)=ᶠ[ae (volume.restrict (U z))] complexPartial W Complex.I:=by
    intro z
    obtain ⟨F,hFs,hFh,hFe⟩:=actualLocalWeyl Y V hweak horth z.val (R z) (hR z) (hRA z)
    have he0:W=ᶠ[ae (volume.restrict (U z))] (fun w=>Y w):=ae_restrict_of_ae_restrict_of_subset (hU z) hWe
    have he:F=ᶠ[ae (volume.restrict (U z))] W:=hFe.trans he0.symm
    have hEq:EqOn F W (U z):=continuousOnEqOfAnnulusAE (hUo z) _ _ hFs.continuous.continuousOn
      (hWs.continuousOn.mono (hU z)) he
    have hd:∀ e,EqOn (complexPartial F e) (complexPartial W e) (U z):=by
      intro e w hw
      have hne:F=ᶠ[𝓝 w] W:=mem_of_superset ((hUo z).mem_nhds hw) hEq
      exact congrArg (fun L:ℂ→L[ℝ]ℝ=>L e) hne.fderiv_eq
    have hv:=actualLocalWeakGradient Y V hweak F hFs z.val (R z) (hR z) (hRA z) hFe
    exact ⟨hv.1.trans ((ae_restrict_mem (hUo z).measurableSet).mono (fun w hw=>hd 1 hw)),
      hv.2.trans ((ae_restrict_mem (hUo z).measurableSet).mono (fun w hw=>hd Complex.I hw))⟩
  have hL:IsLindelof annulus:=by
    have he:=(isLindelof_univ : IsLindelof (univ:Set annulus)).image continuous_subtype_val
    simpa using he
  have hcover:annulus⊆⋃ z:annulus,U z:=by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hUc ⟨z,hz⟩⟩
  obtain ⟨s,hs,hsc⟩:=hL.elim_countable_subcover U hUo hcover
  exact ⟨ae_restrict_of_ae_restrict_of_subset hsc ((ae_restrict_biUnion_iff U hs _).mpr (fun z _=>(hlocal z).1)),
    ae_restrict_of_ae_restrict_of_subset hsc ((ae_restrict_biUnion_iff U hs _).mpr (fun z _=>(hlocal z).2))⟩

#print axioms actualGlobalWeylWithGradient
end
end LuRowlettLogPotential
