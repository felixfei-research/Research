import SemidiskActualRoofChart
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal Topology
namespace SemidiskPhysical

theorem actualRoof_local_full_boundary {Ω:Set Point} (P:PhysicalDiameterChart Ω)
    {e t:ℝ} (he:0<e) (ht:t∈Ioo e (1-e)) :
    ∀ᶠ z in 𝓝 (actualRoofCurve P e t),
      z∈physicalCoord ⁻¹' frontier Ω→z∈actualRoofCurve P e '' roofTrim e := by
  let p:=actualRoofCurve P e t
  let χ:=actualRoofAbscissa P
  let y:=euclideanY ∘ P.F
  have hti:t∈roofTrim e:=Ioo_subset_Icc_self ht
  have ht0:t∈Ioo (0:ℝ) 1:=⟨he.trans ht.1,ht.2.trans (by linarith)⟩
  have hχ:Continuous χ:=euclideanX_lipschitz.continuous.comp P.F.continuous
  have hy:Continuous y:=euclideanY_lipschitz.continuous.comp P.F.continuous
  have hp:χ p=t:=roofCurve_inv P hti
  have hpY:y p=P.body.roof t:=by
    change euclideanY (P.F (actualRoofCurve P e t))=_
    rw [roofCurve_apply P hti,P.F.apply_symm_apply]
    rfl
  obtain ⟨q,hq,hW,_,hWidth,_,_⟩:=P.body.width_trimmed_positive_and_lip e he
  have hWpos:0<P.body.width t:=(mul_pos he hW).trans_le (hWidth t hti)
  have hGap:P.body.floor t<P.body.roof t:=by
    unfold DiameterAlignedBody.width at hWpos
    linarith
  have hF:ContinuousAt (P.body.floor ∘ χ) p :=
    (P.body.floor_continuousAt_central (by rwa [hp])).comp hχ.continuousAt
  have hNear:∀ᶠ z in 𝓝 p,χ z∈Ioo e (1-e):=
    hχ.continuousAt (by rw [hp]; exact Ioo_mem_nhds ht.1 ht.2)
  have hNearY:∀ᶠ z in 𝓝 p,P.body.floor (χ z)<y z:=
    hF.eventually_lt hy.continuousAt (by change P.body.floor (χ p)<y p;rw [hp,hpY];exact hGap)
  filter_upwards [hNear,hNearY] with z hz hZy hzBound
  rw [physicalChart_frontier P] at hzBound
  obtain ⟨q,hq,rfl⟩:=hzBound
  have hx:euclideanX q∈Ioo (0:ℝ) 1:=by
    change euclideanX (P.F (P.F.symm q))∈Ioo e (1-e) at hz
    rw [P.F.apply_symm_apply] at hz
    exact ⟨he.trans hz.1,hz.2.trans (by linarith)⟩
  have hχq:χ (P.F.symm q)=euclideanX q:=by simp [χ,actualRoofAbscissa,Function.comp_apply]
  have hyq:y (P.F.symm q)=euclideanY q:=by simp [y,Function.comp_apply]
  rw [hχq,hyq] at hZy
  have hh:planeCart (euclideanX q) (euclideanY q)∈frontier P.body.carrier:=by rwa [planeCart_reconstruct]
  rcases (P.body.actual_frontier_vertical_iff hx).1 hh with hR|hF
  · have hTrim:euclideanX q∈roofTrim e:=by rw [←hχq];exact Ioo_subset_Icc_self hz
    refine ⟨euclideanX q,hTrim,?_⟩
    rw [roofCurve_apply P hTrim]
    congr 1
    change planeCart (euclideanX q) (P.body.roof (euclideanX q))=q
    rw [←hR,planeCart_reconstruct]
  · exact False.elim (hZy.ne hF.symm)

#print axioms actualRoof_local_full_boundary
end SemidiskPhysical
