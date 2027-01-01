import RobinColumnLocalDerivative
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1700000
theorem hasDerivAt_of_local_increment {c d x : ℝ} (hx : x∈Ioo c d)
    {U j : ℝ→ℝ} (hj : Measurable j) (hc : ContinuousAt j x)
    (h : ∀ y∈Ioo c d,U y-U x=∫ t in x..y,j t) :
    HasDerivAt U (j x) x := by
  have H:=intervalIntegral.integral_hasDerivAt_right (a:=x) (b:=x) (f:=j) IntervalIntegrable.refl
    hj.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have H' := H.const_add (U x)
  apply H'.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  linarith [h y hy]
theorem column_local_ODE (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (w : H1 K) (hF : H1Mass K w=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K w (euclideanX z))
    (b E : ℝ)
    (hP : IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K w)
        (fun x=>(2*b-E*columnHeight K x)*columnProfile K w x))
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    ∃ c d : ℝ,0<c ∧ c<x ∧ x<d ∧ d<1 ∧
      ∃ F P : ℝ→ℝ,Continuous F ∧ Continuous P ∧
        columnProfile K w=ᵐ[volume.restrict (Ioo c d)] F ∧
        columnMomentum K w=ᵐ[volume.restrict (Ioo c d)] P ∧
        ∀ t∈Ioo c d,HasDerivAt F (P t/columnHeight K t) t ∧
          HasDerivAt P ((2*b-E*columnHeight K t)*F t) t := by
  obtain ⟨a,b',ha,hax,hxb,hb',η,hη,hηc,hηm,hRect⟩:=convex_column_rect_exists D K h hx
  let a₀:=(a+x)/2
  let b₀:=(b'+x)/2
  let c:=(a₀+x)/2
  let d:=(b₀+x)/2
  have hI : Icc a₀ b₀⊆Ioo a b':=fun t ht=>⟨by dsimp [a₀] at ht;linarith [ht.1],by dsimp [b₀] at ht;linarith [ht.2]⟩
  have hac : a₀<c:=by dsimp [a₀,c];linarith
  have hdb : d<b₀:=by dsimp [b₀,d];linarith
  let G:=profileRectDerivative K w η
  let F₀:=columnProfile K w
  let P₀:=columnMomentum K w
  let H:=columnHeight K
  have hFG:=column_profile_local_derivative D K h w hF ha hb' hη hηc hηm hRect
  have hFLoc : IntervalLocalIntegral (Ioo a b') F₀:=fun l r hs=>
    bounded_limit_profile_locally_integrable D K h ((Lp.memLp (H1Mass K w)).integrable (by norm_num)) (Lp.stronglyMeasurable _).measurable l r
      (hs.trans (Ioo_subset_Ioo ha.le hb'.le))
  have hGm : Measurable G:=planar_slice_measurable K
    ((hη.continuous.comp euclideanY_lipschitz.continuous).measurable.mul (Lp.stronglyMeasurable (partialMap K.carrier 0 w.val)).measurable)
  have hGL : IntervalLocalIntegral (Ioo a b') G:=fun l r _=>(profile_rect_derivative_integrable K w hη hηc).integrableOn
  obtain ⟨F,hFc,hFae,hFInc⟩:=interval_local_continuous_rep (column_profile_measurable K w) hGm hFLoc hGL hFG.1 hI hac hdb
  have hQm : Measurable (fun t=>(2*b-E*H t)*F₀ t):=(measurable_const.sub
    ((planar_slice_measurable K measurable_const).const_mul E)).mul (column_profile_measurable K w)
  have hPL : IntervalLocalIntegral (Ioo (0:ℝ) 1) P₀:=fun l r _=>(column_momentum_integrable K w).integrableOn
  have hI' : Icc a₀ b₀⊆Ioo (0:ℝ) 1:=hI.trans (Ioo_subset_Ioo ha.le hb'.le)
  obtain ⟨P,hPc,hPae,hPInc⟩:=interval_local_continuous_rep (column_momentum_measurable K w) hQm hPL
    (column_momentum_rhs_local D K h w hF b E) hP hI' hac hdb
  have hsmall : Ioo c d⊆Ioo a b':= Ioo_subset_Icc_self.trans ((show Icc c d⊆Icc a₀ b₀ from fun t ht=>⟨hac.le.trans ht.1,ht.2.trans hdb.le⟩).trans hI)
  have hsmall' : Ioo c d⊆Ioo (0:ℝ) 1:=hsmall.trans (Ioo_subset_Ioo ha.le hb'.le)
  have hFae' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo c d⊆Icc c d) hFae
  have hPae' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self : Ioo c d⊆Icc c d) hPae
  have hGae : G=ᵐ[volume.restrict (Ioo c d)] fun t=>P t/H t := by
    filter_upwards [hPae',ae_restrict_of_ae_restrict_of_subset hsmall hFG.2,ae_restrict_mem measurableSet_Ioo] with t hp hh ht
    have hpH : 0<H t:=by
      change 0<planarSliceIntegral K (fun _=>1) t
      rw [(bounded_limit_width D K h (hsmall' ht)).1]
      exact (bounded_limit_width D K h (hsmall' ht)).2
    change G t=P t/H t
    rw [←hp,hh]
    exact (mul_div_cancel_left₀ _ hpH.ne').symm
  have hQae : (fun t=>(2*b-E*H t)*F₀ t)=ᵐ[volume.restrict (Ioo c d)] fun t=>(2*b-E*H t)*F t :=
    hFae'.mono fun t ht=>by change (2*b-E*H t)*columnProfile K w t=(2*b-E*H t)*F t;rw [ht]
  have hHm : Measurable H:=planar_slice_measurable K measurable_const
  refine ⟨c,d,by dsimp [c,a₀];linarith,by dsimp [c,a₀];linarith,by dsimp [d,b₀];linarith,
    by dsimp [d,b₀];linarith,F,P,hFc,hPc,hFae',hPae',?_⟩
  intro t ht
  have hPos : 0<H t:=by
    change 0<planarSliceIntegral K (fun _=>1) t
    rw [(bounded_limit_width D K h (hsmall' ht)).1]
    exact (bounded_limit_width D K h (hsmall' ht)).2
  have hHC:=column_height_continuousAt D K h (hsmall' ht)
  have hLocal {j k : ℝ→ℝ} (hAE : j=ᵐ[volume.restrict (Ioo c d)] k) (y : ℝ) (hy : y∈Ioo c d) :
      (∫ z in t..y,j z)=∫ z in t..y,k z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hAE] with z hz hz'
    apply hz
    have hz'':z∈uIcc t y:=uIoc_subset_uIcc hz'
    rw [uIcc] at hz''
    exact ⟨(lt_min ht.1 hy.1).trans_le hz''.1,hz''.2.trans_lt (max_lt ht.2 hy.2)⟩
  constructor
  · apply hasDerivAt_of_local_increment ht (hPc.measurable.div hHm) (hPc.continuousAt.div hHC hPos.ne')
    intro y hy
    exact (hFInc t y ht hy).trans (hLocal hGae y hy)
  · apply hasDerivAt_of_local_increment ht ((measurable_const.sub (hHm.const_mul E)).mul hFc.measurable)
      ((continuousAt_const.sub (continuousAt_const.mul hHC)).mul hFc.continuousAt)
    intro y hy
    exact (hPInc t y ht hy).trans (hLocal hQae y hy)
#print axioms hasDerivAt_of_local_increment
#print axioms column_local_ODE
end RobinFull
