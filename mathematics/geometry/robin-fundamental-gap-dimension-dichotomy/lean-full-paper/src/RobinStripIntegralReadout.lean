import RobinProductL2Moment
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem strip_interval_moment_readout (J:Set ℝ) (a b:ℝ)
    (F:Lp ℝ 2 (volume:Measure (Point 2))) {g ψ:ℝ→ℝ}
    (hg:Measurable g) (hgL:MemLp g 2 volume) (hSupp:Function.support g⊆J)
    (hψ:Continuous ψ):
    (∫ z,(limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) z*F z)=
      ∫ x,g x*(∫ y in Ioo (0:ℝ) 1,ψ y*F (stripCoordinates a b (x,y))) := by
  let C:=stripCoordinates a b
  let η:ℝ→ℝ:=(Ioo (0:ℝ) 1).indicator ψ
  have hψL:MemLp ψ 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
    obtain ⟨M,hM⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hψ.continuousOn
    apply MemLp.of_bound hψ.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hM y (Ioo_subset_Icc_self hy)
  have hηL:MemLp η 2 volume:=(memLp_indicator_iff_restrict measurableSet_Ioo).2 hψL
  have hη:Measurable η:=hψ.measurable.indicator measurableSet_Ioo
  let P (p:ℝ×ℝ):=F (C p)
  have hP:Measurable P:=(Lp.stronglyMeasurable F).measurable.comp C.measurable
  have hp:MemLp P 2 volume:=(Lp.memLp F).comp_measurePreserving (strip_coordinates_preserving a b)
  have H:=product_moment_pairing hP hp hη hηL hg hgL
  rw [←(strip_coordinates_preserving a b).integral_comp C.measurableEmbedding (fun z=>(limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) z*F z)]
  have H1:(∫ p:ℝ×ℝ,(limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) (C p)*F (C p))=
      ∫ p:ℝ×ℝ,g p.1*η p.2*P p := by
    apply integral_congr_ae
    exact ae_of_all _ fun p=>by
      rcases p with ⟨x,y⟩
      change (limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) (C (x,y))*F (C (x,y))=g x*η y*P (x,y)
      by_cases hx:x∈J
      · by_cases hy:y∈Ioo (0:ℝ) 1
        · have hz:C (x,y)∈limitStrip J a b:=(strip_coordinates_mem J a b x y).2 ⟨hx,hy⟩
          rw [indicator_of_mem hz,show η y=ψ y from indicator_of_mem hy _]
          change g (euclideanX (C (x,y)))*ψ (euclideanY (C (x,y))-(a*euclideanX (C (x,y))+b))*F (C (x,y))=_
          have he:C (x,y)=planeCart x (a*x+b+y):=strip_coordinates_apply a b x y
          rw [he,planeCart_x,planeCart_y,show a*x+b+y-(a*x+b)=y by ring]
          rfl
        · have hz:C (x,y)∉limitStrip J a b:=fun H=>hy ((strip_coordinates_mem J a b x y).1 H).2
          simp [hz,η,hy]
      · have hg0:g x=0:=Function.notMem_support.mp (fun H=>hx (hSupp H))
        have hz:C (x,y)∉limitStrip J a b:=fun H=>hx ((strip_coordinates_mem J a b x y).1 H).1
        simp [hz,hg0]
  change (∫ p:ℝ×ℝ,(limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) (C p)*F (C p))=_
  rw [H1,H]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change g x*productMoment P η x=g x*(∫ y in Ioo (0:ℝ) 1,ψ y*F (C (x,y)))
    congr 1
    unfold productMoment
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by change η y*P (x,y)=_;by_cases hy:y∈Ioo (0:ℝ) 1 <;> simp [η,hy,P,C]
#print axioms strip_interval_moment_readout
end RobinFull
