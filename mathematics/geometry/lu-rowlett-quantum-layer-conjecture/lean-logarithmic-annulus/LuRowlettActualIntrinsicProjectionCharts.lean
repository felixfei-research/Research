import LuRowlettActualProjectionInverseDerivative
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section
variable {P E Q:Type*} [MetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [CompleteSpace Q]

/-- The actual pointwise intrinsic inverse chart follows from the
finite-dimensional inverse function theorem in an original surface chart,
the normal rotation bound, and the intrinsic length-metric property.
No pointwise inverse Lipschitz constant or inverse chart is assumed. -/
theorem intrinsicProjectionPointInverseChart
    (emb:P→E) (hlen:IntrinsicLengthControlled emb) (F:P→Q) (I:Q→ₗᵢ[ℝ]E)
    (N:P→E) (n₀:E) (hunit:‖n₀‖=1)
    (chart:OpenPartialHomeomorph P Q) (x:P) (hx:x∈chart.source)
    (hA:∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z)
    (hF:∀ z∈chart.target,ContDiffAt ℝ 1 (F ∘ chart.symm) z)
    (hImm:∀ z∈chart.target,Function.Injective (fderiv ℝ (emb ∘ chart.symm) z))
    (htan:∀ z∈chart.target,∀ v,⟪(fderiv ℝ (emb ∘ chart.symm) z) v,N (chart.symm z)⟫_ℝ=0)
    (hclose:∀ z∈chart.target,‖n₀-N (chart.symm z)‖≤1/2)
    (hP:∀ z∈chart.target,normalProjectionCLM n₀ (emb (chart.symm z))=I (F (chart.symm z))):
    Nonempty (PointInverseChart F x):=by
  let A:=emb ∘ chart.symm
  let f:=F ∘ chart.symm
  have hf':∀ z∈chart.target,Function.Injective (fderiv ℝ f z):=by
    intro z hz
    exact projectedChartDerivativeInjective A f I (N (chart.symm z)) n₀ chart.target chart.open_target z hz (hA z hz)
      ((hF z hz).differentiableAt (by norm_num)) (hImm z hz) hunit (hclose z hz) (htan z hz) hP
  let L:=fun z (hz:z∈chart.target)=>ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
      (LinearMap.ker_eq_bot.mpr (hf' z hz)) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (hf' z hz)))
  have hL:∀ z (hz:z∈chart.target),HasStrictFDerivAt f (L z hz : Q→L[ℝ]Q) z:=by
    intro z hz
    simpa only [L,ContinuousLinearEquiv.coe_ofBijective] using (hF z hz).hasStrictFDerivAt (by norm_num)
  let z₀:=chart x
  have hz₀:z₀∈chart.target:=chart.map_source hx
  let e₀:OpenPartialHomeomorph Q Q:=(hL z₀ hz₀).toOpenPartialHomeomorph f
  have he₀:(e₀:Q→Q)=f:= (hL z₀ hz₀).toOpenPartialHomeomorph_coe
  have hzs:z₀∈e₀.source:=(hL z₀ hz₀).mem_toOpenPartialHomeomorph_source
  let e:=chart.trans e₀
  have hxs:x∈e.source:=by rw [OpenPartialHomeomorph.trans_source];exact ⟨hx,hzs⟩
  have heF:∀ u∈e.source,e u=F u:=by
    intro u hu
    have hu':u∈chart.source:=by rw [OpenPartialHomeomorph.trans_source] at hu;exact hu.1
    change e₀ (chart u)=F u
    rw [he₀]
    change F (chart.symm (chart u))=F u
    rw [chart.left_inv hu']
  have hxt:F x∈e.target:=heF x hxs ▸ e.map_source hxs
  have hInv:∀ q∈e.target,DifferentiableAt ℝ (emb ∘ e.symm) q:=by
    intro q hq
    have hq':q∈e₀.target ∧ e₀.symm q∈chart.target:=by
      rw [OpenPartialHomeomorph.trans_target] at hq;exact hq
    have hD:HasStrictFDerivAt (e₀:Q→Q) (L (e₀.symm q) hq'.2:Q→L[ℝ]Q) (e₀.symm q):=by
      rw [he₀];exact hL _ hq'.2
    have hInv₀:HasStrictFDerivAt (e₀.symm:Q→Q) ((L (e₀.symm q) hq'.2).symm:Q→L[ℝ]Q) q:=
      e₀.hasStrictFDerivAt_symm hq'.1 hD
    exact (hA _ hq'.2).comp q hInv₀.differentiableAt
  have hTangInv:∀ q∈e.target,∀ v,⟪(fderiv ℝ (emb ∘ e.symm) q) v,N (e.symm q)⟫_ℝ=0:=by
    intro q hq v
    have hq':q∈e₀.target ∧ e₀.symm q∈chart.target:=by
      rw [OpenPartialHomeomorph.trans_target] at hq;exact hq
    have hD:HasStrictFDerivAt (e₀:Q→Q) (L (e₀.symm q) hq'.2:Q→L[ℝ]Q) (e₀.symm q):=by
      rw [he₀];exact hL _ hq'.2
    have hInv₀:HasStrictFDerivAt (e₀.symm:Q→Q) ((L (e₀.symm q) hq'.2).symm:Q→L[ℝ]Q) q:=
      e₀.hasStrictFDerivAt_symm hq'.1 hD
    have hh:=((hA _ hq'.2).hasFDerivAt.comp q hInv₀.hasFDerivAt).fderiv
    change ⟪(fderiv ℝ ((emb ∘ chart.symm) ∘ e₀.symm) q) v,N (chart.symm (e₀.symm q))⟫_ℝ=0
    rw [hh,ContinuousLinearMap.comp_apply]
    exact htan _ hq'.2 _
  have hCloseInv:∀ q∈e.target,‖n₀-N (e.symm q)‖≤1/2:=by
    intro q hq
    have hq':q∈e₀.target ∧ e₀.symm q∈chart.target:=by
      rw [OpenPartialHomeomorph.trans_target] at hq;exact hq
    exact hclose _ hq'.2
  have hPInv:∀ q∈e.target,normalProjectionCLM n₀ ((emb ∘ e.symm) q)=I q:=by
    intro q hq
    have hq':q∈e₀.target ∧ e₀.symm q∈chart.target:=by
      rw [OpenPartialHomeomorph.trans_target] at hq;exact hq
    change normalProjectionCLM n₀ (emb (chart.symm (e₀.symm q)))=_
    rw [hP _ hq'.2]
    have heq:F (e.symm q)=q:= (heF _ (e.map_target hq)).symm.trans (e.right_inv hq)
    exact congrArg I heq
  have hNorm:∀ q∈e.target,‖fderiv ℝ (emb ∘ e.symm) q‖≤2:=fun q hq=>
    projectedInverseDerivativeBound _ I (N (e.symm q)) n₀ e.target e.open_target q hq (hInv q hq) hunit (hCloseInv q hq) (hTangInv q hq) hPInv
  obtain ⟨a,ha,haU⟩:=Metric.isOpen_iff.mp e.open_source x hxs
  obtain ⟨b,hb,hbU⟩:=Metric.isOpen_iff.mp e.open_target (F x) hxt
  let δ:=min (a/4) b
  have hδ:0<δ:=lt_min (by linarith) hb
  have hδU:ball (F x) δ⊆e.target:=(ball_subset_ball (min_le_right _ _)).trans hbU
  have hδS:ball x (4*δ)⊆e.source:=(ball_subset_ball (by dsimp [δ];linarith [min_le_left (a/4) b])).trans haU
  refine ⟨⟨δ,hδ,e.symm,?_,?_,?_⟩⟩
  · intro y hy
    exact (heF _ (e.map_target (hδU hy))).symm.trans (e.right_inv (hδU hy))
  · intro y z hy hz
    exact intrinsicInverseLipschitzFromAmbientDerivative emb hlen e.symm (F x) δ
      (e.continuousOn_symm.mono hδU) (fun q hq=>hInv q (hδU hq)) (fun q hq=>hNorm q (hδU hq)) z hz y hy
  · intro y hy u hu hFu
    have hEu:e u=y:=(heF u (hδS hu)).trans hFu
    rw [←hEu,e.left_inv (hδS hu)]

#print axioms intrinsicProjectionPointInverseChart
end
end LuRowlettLogPotential
