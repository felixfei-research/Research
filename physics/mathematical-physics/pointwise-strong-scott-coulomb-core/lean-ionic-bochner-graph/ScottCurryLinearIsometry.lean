import ScottPhysicalCurryL2

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "L" => Lp F 2 (volume:Measure (Space 3))
set_option maxHeartbeats 1500000

theorem actual_product_fiber_add (U V:P):
    ∀ᵐ x ∂(volume:Measure (Space 3)),productFiberLp (U+V) x=productFiberLp U x+productFiberLp V x:=by
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3) (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have h:=Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add U V))
  filter_upwards [actual_product_memLp_slice U,actual_product_memLp_slice V,actual_product_memLp_slice (U+V),h] with x hu hv hw h
  rw [product_fiber_eq_toLp _ _ hu,product_fiber_eq_toLp _ _ hv,product_fiber_eq_toLp _ _ hw]
  apply Lp.ext
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp,hw.coeFn_toLp,Lp.coeFn_add (hu.toLp _) (hv.toLp _),h] with y h1 h2 h3 h4 h5
  rw [h3,h4,Pi.add_apply,h1,h2]
  exact h5

theorem actual_product_fiber_smul (c:ℂ)(U:P):
    ∀ᵐ x ∂(volume:Measure (Space 3)),productFiberLp (c • U) x=c • productFiberLp U x:=by
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3) (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have h:=Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c U))
  filter_upwards [actual_product_memLp_slice U,actual_product_memLp_slice (c • U),h] with x hu hv h
  rw [product_fiber_eq_toLp _ _ hu,product_fiber_eq_toLp _ _ hv]
  apply Lp.ext
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp,Lp.coeFn_smul c (hu.toLp _),h] with y h1 h2 h3 h4
  rw [h2,h3,Pi.smul_apply,h1]
  exact h4

def physicalCurryLinear (e:Fin (d+3)≃Fin d⊕Fin 3):P→ₗ[ℂ] L where
  toFun:=physicalCurryLp e
  map_add' U V:=by
    apply Lp.ext
    filter_upwards [(physical_product_curry_memLp e U).coeFn_toLp,(physical_product_curry_memLp e V).coeFn_toLp,
      (physical_product_curry_memLp e (U+V)).coeFn_toLp,Lp.coeFn_add (physicalCurryLp e U) (physicalCurryLp e V),
      actual_product_fiber_add U V] with x h1 h2 h3 h4 h5
    change physicalCurryLp e (U+V) x=(physicalCurryLp e U+physicalCurryLp e V) x
    change physicalCurryLp e U x=productFiberLp U x at h1
    change physicalCurryLp e V x=productFiberLp V x at h2
    change physicalCurryLp e (U+V) x=productFiberLp (U+V) x at h3
    rw [h3,h4,Pi.add_apply,h1,h2,h5]
  map_smul' c U:=by
    apply Lp.ext
    filter_upwards [(physical_product_curry_memLp e U).coeFn_toLp,(physical_product_curry_memLp e (c • U)).coeFn_toLp,
      Lp.coeFn_smul c (physicalCurryLp e U),actual_product_fiber_smul c U] with x h1 h2 h3 h4
    change physicalCurryLp e (c • U) x=(c • physicalCurryLp e U) x
    change physicalCurryLp e U x=productFiberLp U x at h1
    change physicalCurryLp e (c • U) x=productFiberLp (c • U) x at h2
    rw [h2,h3,Pi.smul_apply,h1,h4]

/-- Exact linear isometry from the actual product L² into the Bochner
tag-space L², obtained by the proved measurable physical currying. -/
def physicalCurryIsometry (e:Fin (d+3)≃Fin d⊕Fin 3):P→ₗᵢ[ℂ] L where
  toLinearMap:=physicalCurryLinear e
  norm_map' U:=(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (physical_curry_norm_sq e U)

theorem physical_curry_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(U:P):
    physicalCurryIsometry e U=ᵐ[volume] productFiberLp U:=
  (physical_product_curry_memLp e U).coeFn_toLp

theorem physical_curry_compact_field_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(f:Space (d+3)→H)
    (hc:ContDiff ℝ 2 f)(hs:HasCompactSupport f):
    physicalCurryIsometry e (physicalCoordinateUnitary e (compactSmoothL2 f (hc.of_le (by norm_num)) hs))=ᵐ[volume]
      compactSpectatorLp e f hc hs:=by
  let U:=physicalCoordinateUnitary e (compactSmoothL2 f (hc.of_le (by norm_num)) hs)
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3) (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hRaw:=Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (physical_compact_slice_ae e f hc hs))
  filter_upwards [physical_curry_ae e U,actual_product_memLp_slice U,hRaw] with x h1 hx h2
  change physicalCurryIsometry e U x=_
  rw [h1,product_fiber_eq_toLp U x hx]
  have hC:MemLp (spectatorSlice e f x) 2 volume:=
    (spectator_slice_smooth e f hc x).continuous.memLp_of_hasCompactSupport (spectator_slice_support e f hs x)
  change hx.toLp _=hC.toLp _
  apply Lp.ext
  filter_upwards [hx.coeFn_toLp,hC.coeFn_toLp,h2] with y h3 h4 h5
  rw [h3,h4]
  exact h5

end
end ScottKinetic
#print axioms ScottKinetic.actual_product_fiber_add
#print axioms ScottKinetic.actual_product_fiber_smul
#print axioms ScottKinetic.physical_curry_compact_field_ae
