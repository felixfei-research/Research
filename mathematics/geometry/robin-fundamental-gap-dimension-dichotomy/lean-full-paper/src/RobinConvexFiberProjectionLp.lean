import RobinConvexFiberProjection
import RobinAlignedRemainderL2
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem convex_axial_ae (K : Region 2) {p : ℝ→Prop}
    (hm : MeasurableSet {x|p x}) (hp : ∀ᵐ x ∂(volume:Measure ℝ),p x) :
    ∀ᵐ z ∂BulkMeasure K.carrier,p (euclideanX z) := by
  let S : Set ℝ := {x|¬p x}
  have hS : MeasurableSet S:=hm.compl
  have h0 : volume S=0 := ae_iff.mp hp
  have hProd : (volume:Measure (ℝ×ℝ)) (S×ˢ(univ:Set ℝ))=0 := by
    change ((volume:Measure ℝ).prod volume) (S×ˢ(univ:Set ℝ))=0
    rw [Measure.prod_prod,h0,zero_mul]
  have hPre : (volume:Measure (Point 2)) (euclideanCoordinates ⁻¹' (S×ˢ(univ:Set ℝ)))=0 := by
    rw [euclideanCoordinates_volumePreserving.measure_preimage (hS.prod MeasurableSet.univ).nullMeasurableSet,hProd]
  apply ae_iff.mpr
  have hm' : MeasurableSet {z : Point 2|¬p (euclideanX z)} :=
    hm.compl.preimage euclideanX_lipschitz.continuous.measurable
  unfold BulkMeasure
  rw [Measure.restrict_apply hm']
  apply measure_mono_null _ hPre
  intro z hz
  exact ⟨hz.1,mem_univ _⟩
theorem convex_fiber_mean_sub_ae (K : Region 2) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure K.carrier)) (hg : MemLp g 2 (BulkMeasure K.carrier)) :
    ∀ᵐ x ∂(volume:Measure ℝ),
      convexFiberMean K (fun z=>f z-g z) x=convexFiberMean K f x-convexFiberMean K g x := by
  filter_upwards [convex_fiber_l2_ae K hmf hf,convex_fiber_l2_ae K hmg hg] with x hF hG
  let S:=convexOpenFiber K x
  haveI : IsFiniteMeasure (volume.restrict S) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono subset_closure).trans_lt (convex_open_fiber_bounded K x).isCompact_closure.measure_lt_top
  unfold convexFiberMean
  simp only [convex_fiber_integral]
  rw [integral_sub (hF.integrable (by norm_num)) (hG.integrable (by norm_num)),sub_div]
theorem convex_bulk_remainder_sub_ae (K : Region 2) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure K.carrier)) (hg : MemLp g 2 (BulkMeasure K.carrier)) :
    convexFiberRemainder K (fun z=>f z-g z) =ᵐ[BulkMeasure K.carrier]
      fun z=>convexFiberRemainder K f z-convexFiberRemainder K g z := by
  have H:=convex_axial_ae K (measurableSet_eq_fun
    (convex_fiber_mean_measurable K (hmf.sub hmg))
    ((convex_fiber_mean_measurable K hmf).sub (convex_fiber_mean_measurable K hmg)))
    (convex_fiber_mean_sub_ae K hmf hmg hf hg)
  filter_upwards [H] with z hz
  unfold convexFiberRemainder
  rw [hz]
  ring
theorem convex_remainder_L2_contract (K : Region 2) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    ‖(convex_fiber_remainder_memLp K hm hf).toLp (convexFiberRemainder K f)‖≤‖hf.toLp f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [real_memLp_norm_sq_integral,real_memLp_norm_sq_integral]
  exact convex_fiber_remainder_contract K hm hf
theorem convex_remainder_L2_difference (K : Region 2) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure K.carrier))
    (hg : MemLp g 2 (BulkMeasure K.carrier)) :
    ‖(convex_fiber_remainder_memLp K hmf hf).toLp (convexFiberRemainder K f)-
      (convex_fiber_remainder_memLp K hmg hg).toLp (convexFiberRemainder K g)‖≤‖hf.toLp f-hg.toLp g‖ := by
  let F:=convex_fiber_remainder_memLp K hmf hf
  let G:=convex_fiber_remainder_memLp K hmg hg
  let H:=convex_fiber_remainder_memLp K (hmf.sub hmg) (hf.sub hg)
  have he : H.toLp (convexFiberRemainder K (fun z=>f z-g z))=
      F.toLp (convexFiberRemainder K f)-G.toLp (convexFiberRemainder K g) := by
    apply Lp.ext
    filter_upwards [H.coeFn_toLp,F.coeFn_toLp,G.coeFn_toLp,Lp.coeFn_sub (F.toLp _) (G.toLp _),
      convex_bulk_remainder_sub_ae K hmf hmg hf hg] with z hz hfz hgz hsub hR
    rw [hz,hsub]
    change convexFiberRemainder K (fun z=>f z-g z) z=F.toLp _ z-G.toLp _ z
    rw [hfz,hgz,hR]
  change ‖F.toLp _-G.toLp _‖≤_
  rw [←he,←MemLp.toLp_sub hf hg]
  exact convex_remainder_L2_contract K (hmf.sub hmg) (hf.sub hg)
def convexRemainderLp (K : Region 2)
    (f : BulkL2 K.carrier) : BulkL2 K.carrier :=
  (convex_fiber_remainder_memLp K (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).toLp (convexFiberRemainder K f)
theorem convex_remainderLp_ae (K : Region 2) (f : BulkL2 K.carrier) :
    convexRemainderLp K f=ᵐ[BulkMeasure K.carrier] convexFiberRemainder K f :=
  MemLp.coeFn_toLp _
theorem convex_remainderLp_lipschitz (K : Region 2) :
    LipschitzWith 1 (convexRemainderLp K) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have hF : (Lp.memLp f).toLp (fun z=>f z)=f := Lp.ext (Lp.memLp f).coeFn_toLp
  have hG : (Lp.memLp g).toLp (fun z=>g z)=g := Lp.ext (Lp.memLp g).coeFn_toLp
  have H:=convex_remainder_L2_difference K (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable (Lp.memLp f) (Lp.memLp g)
  change ‖convexRemainderLp K f-convexRemainderLp K g‖≤_ at H
  rw [hF,hG] at H
  simpa [dist_eq_norm] using H
theorem convex_remainderLp_of_memLp (K : Region 2) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    convexRemainderLp K (hf.toLp f)=
      (convex_fiber_remainder_memLp K hm hf).toLp (convexFiberRemainder K f) := by
  let F:=hf.toLp f
  have H:=convex_remainder_L2_difference K (Lp.stronglyMeasurable F).measurable hm (Lp.memLp F) hf
  have he : (Lp.memLp F).toLp (fun z=>F z)=F:=Lp.ext (Lp.memLp F).coeFn_toLp
  rw [he] at H
  change ‖convexRemainderLp K F-(convex_fiber_remainder_memLp K hm hf).toLp (convexFiberRemainder K f)‖≤‖F-F‖ at H
  rw [sub_self,norm_zero] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
#print axioms convex_axial_ae
#print axioms convex_fiber_mean_sub_ae
#print axioms convex_bulk_remainder_sub_ae
#print axioms convex_remainder_L2_contract
#print axioms convex_remainder_L2_difference
#print axioms convex_remainderLp_ae
#print axioms convex_remainderLp_lipschitz
#print axioms convex_remainderLp_of_memLp
end RobinFull
