import ScottPhysicalTagProductPotentials

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
set_option maxHeartbeats 1200000

/-- Actual currying commutes with multiplication by any real tag-only
scalar for which the physical product fields already belong to L². -/
theorem curried_scalar_multiplier (S:F→L[ℂ] K)(U V:P)(a:Space 3→ℝ)(g h:Space 3→K)
    (hV:∀ᵐ z ∂(volume:Measure (Space d)).prod (volume:Measure (Space 3)),V z=a z.2 • U z)
    (hg:g=ᵐ[volume] fun x=>S (productFiberLp U x))
    (hh:h=ᵐ[volume] fun x=>S (productFiberLp V x)):
    ∀ᵐ x ∂(volume:Measure (Space 3)),h x=a x • g x:=by
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3)
    (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hV':∀ᵐ x ∂(volume:Measure (Space 3)),∀ᵐ y ∂(volume:Measure (Space d)),V (y,x)=a x • U (y,x):=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hV)
  filter_upwards [hV',actual_product_memLp_slice U,actual_product_memLp_slice V,hg,hh] with x hV hu hv h1 h2
  have hF:productFiberLp V x=a x • productFiberLp U x:=by
    rw [product_fiber_eq_toLp V x hv,product_fiber_eq_toLp U x hu]
    apply Lp.ext
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp,Lp.coeFn_smul (a x) (hu.toLp _),hV] with y h1 h2 h3 h4
    rw [h2,h3,Pi.smul_apply,h1]
    exact h4
  exact h2.trans ((congrArg S hF).trans ((S.toLinearMap.map_smul_of_tower (a x) _).trans
    (congrArg (fun v:K=>a x • v) h1.symm)))

end
end ScottKinetic
#print axioms ScottKinetic.curried_scalar_multiplier
