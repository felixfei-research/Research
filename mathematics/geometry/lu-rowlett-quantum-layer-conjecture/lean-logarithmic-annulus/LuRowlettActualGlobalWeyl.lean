import LuRowlettActualLocalWeyl
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem actualAnnulusLocalRadius (z:annulus):∃ R:ℝ,0<R ∧ closedBall (z:ℂ) (3*R)⊆annulus:=by
  obtain ⟨r,hr,hs⟩:=Metric.isOpen_iff.mp LuRowlettActual.open_annulus z.val z.property
  exact ⟨r/4,by positivity,(closedBall_subset_ball (by linarith)).trans hs⟩

/-- Global smooth harmonic representative of the actual annular residual,
obtained by patching the local Weyl representatives through a.e. equality
on every open overlap, and a countable subcover for the final global
a.e. statement. -/
theorem actualGlobalWeyl (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0) :
    ∃ W:ℂ→ℝ,ContDiffOn ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W annulus ∧
      HarmonicOnNhd W annulus ∧ W=ᶠ[ae annulusMeasure] (fun w=>Y w) := by
  classical
  choose R hR hRA using actualAnnulusLocalRadius
  have hloc:∀ z:annulus,∃ W:ℂ→ℝ,ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) W ∧
      HarmonicOnNhd W (ball (z:ℂ) (R z)) ∧ W=ᶠ[ae (volume.restrict (ball (z:ℂ) (R z)))] (fun w=>Y w):=
    fun z=>actualLocalWeyl Y V hweak horth z.val (R z) (hR z) (hRA z)
  choose W hWs hWh hWe using hloc
  let U:=fun z:annulus=>ball z.val (R z)
  have hU:∀ z,U z⊆annulus:=fun z=>ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [hR z])).trans (hRA z))
  have hUo:∀ z,IsOpen (U z):=fun _=>isOpen_ball
  have hUc:∀ z:annulus,z.val∈U z:=fun z=>mem_ball_self (hR z)
  have hWov:∀ z t:annulus,EqOn (W z) (W t) (U z∩U t):=by
    intro z t
    apply continuousOnEqOfAnnulusAE ((hUo z).inter (hUo t)) _ _ (hWs z).continuous.continuousOn (hWs t).continuous.continuousOn
    have hz:W z=ᶠ[ae (volume.restrict (U z∩U t))] (fun w=>Y w):=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hWe z)
    have ht:W t=ᶠ[ae (volume.restrict (U z∩U t))] (fun w=>Y w):=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hWe t)
    exact hz.trans ht.symm
  let G:=fun w:ℂ=>if hw:w∈annulus then W ⟨w,hw⟩ w else 0
  have hG:∀ z:annulus,EqOn G (W z) (U z):=by
    intro z w hw
    have ha:=hU z hw
    simp only [G,dif_pos ha]
    exact hWov ⟨w,ha⟩ z ⟨hUc ⟨w,ha⟩,hw⟩
  have hGn:∀ z:annulus,G=ᶠ[𝓝 z.val] W z:=fun z=>
    mem_of_superset ((hUo z).mem_nhds (hUc z)) (hG z)
  refine ⟨G,?_,?_,?_⟩
  · intro z hz
    exact ((hWs ⟨z,hz⟩).contDiffAt.congr_of_eventuallyEq (hGn ⟨z,hz⟩)).contDiffWithinAt
  · intro z hz
    exact (harmonicAt_congr_nhds (hGn ⟨z,hz⟩)).mpr (hWh ⟨z,hz⟩ z (hUc ⟨z,hz⟩))
  · have hL:IsLindelof annulus:=by
      have he:=(isLindelof_univ : IsLindelof (univ:Set annulus)).image continuous_subtype_val
      simpa using he
    have hcover:annulus⊆⋃ z:annulus,U z:=by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,hUc ⟨z,hz⟩⟩
    obtain ⟨s,hs,hsc⟩:=hL.elim_countable_subcover U hUo hcover
    have he:∀ᵐ w∂volume.restrict (⋃ z∈s,U z),G w=Y w:=
      (ae_restrict_biUnion_iff U hs _).mpr (fun z _=>by
        filter_upwards [hWe z,ae_restrict_mem (hUo z).measurableSet] with w hw hwu
        exact (hG z hwu).trans hw)
    exact ae_restrict_of_ae_restrict_of_subset hsc he

#print axioms actualGlobalWeyl
end
end LuRowlettLogPotential
