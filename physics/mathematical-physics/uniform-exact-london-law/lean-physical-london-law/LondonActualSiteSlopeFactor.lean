import LondonActualGroupFormParity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonAtomicSlope (φ:E→ℝ)(x v:E):ℝ:=deriv (fun t:ℝ=>φ (x+t•v)) 0

def londonPairSlopeL (ψ:E→E→ℝ)(x z v:E):ℝ:=deriv (fun t:ℝ=>ψ (x+t•v) z) 0
def londonPairSlopeR (ψ:E→E→ℝ)(x z v:E):ℝ:=deriv (fun t:ℝ=>ψ x (z+t•v)) 0

/-- Exact physical directional derivative of a many-site ground
product. This follows from the actual site-line and product
differentiation, not a factor supplied to the energy ledger. -/
theorem actual_london_ground_product_slope (φ:S→E→ℝ)(x:S→E)(i:S)(v:E):
    londonSiteSlope (londonGroundProduct φ) x i v=
      londonAtomicSlope (φ i) (x i) v * ∏k∈Finset.univ.erase i,φ k (x k):=by
  unfold londonSiteSlope londonAtomicSlope
  have hEq:(fun t:ℝ=>londonGroundProduct φ (londonSiteLine x i v t))=
      fun t:ℝ=>φ i (x i+t•v)*(∏k∈Finset.univ.erase i,φ k (x k)):=by
    funext t
    unfold londonGroundProduct londonSiteLine
    rw [←Finset.mul_prod_erase Finset.univ (fun k=>φ k (Function.update x i (x i+t•v) k)) (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hEq,deriv_mul_const_field]

theorem actual_london_pair_product_slope_left (φ:S→E→ℝ)(ψ:E→E→ℝ)(x:S→E)(i j:S)(hij:i≠j)(v:E):
    londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x i v=
      londonPairSlopeL ψ (x i) (x j) v*∏k∈(Finset.univ.erase i).erase j,φ k (x k):=by
  unfold londonSiteSlope londonPairSlopeL
  have hEq:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x i v t))=
      fun t:ℝ=>ψ (x i+t•v) (x j)*(∏k∈(Finset.univ.erase i).erase j,φ k (x k)):=by
    funext t
    unfold londonPairOrbitalProduct londonSiteLine
    rw [Function.update_self,Function.update_of_ne hij.symm]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [hEq,deriv_mul_const_field]

theorem actual_london_pair_product_slope_right (φ:S→E→ℝ)(ψ:E→E→ℝ)(x:S→E)(i j:S)(hij:i≠j)(v:E):
    londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x j v=
      londonPairSlopeR ψ (x i) (x j) v*∏k∈(Finset.univ.erase i).erase j,φ k (x k):=by
  unfold londonSiteSlope londonPairSlopeR
  have hEq:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x j v t))=
      fun t:ℝ=>ψ (x i) (x j+t•v)*(∏k∈(Finset.univ.erase i).erase j,φ k (x k)):=by
    funext t
    unfold londonPairOrbitalProduct londonSiteLine
    rw [Function.update_self,Function.update_of_ne hij]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hEq,deriv_mul_const_field]

theorem actual_london_pair_product_slope_spectator (φ:S→E→ℝ)(ψ:E→E→ℝ)
    (x:S→E)(i j k:S)(hki:k≠i)(hkj:k≠j)(v:E):
    londonSiteSlope (londonPairOrbitalProduct φ ψ i j) x k v=
      (ψ (x i) (x j)*londonAtomicSlope (φ k) (x k) v)*∏l∈((Finset.univ.erase i).erase j).erase k,φ l (x l):=by
  unfold londonSiteSlope londonAtomicSlope
  have hk:k∈(Finset.univ.erase i).erase j:=by simp [hki,hkj]
  have hEq:(fun t:ℝ=>londonPairOrbitalProduct φ ψ i j (londonSiteLine x k v t))=
      fun t:ℝ=>ψ (x i) (x j)*(φ k (x k+t•v)*(∏l∈((Finset.univ.erase i).erase j).erase k,φ l (x l))):=by
    funext t
    unfold londonPairOrbitalProduct londonSiteLine
    rw [Function.update_of_ne hki.symm,Function.update_of_ne hkj.symm,
      ←Finset.mul_prod_erase _ (fun l=>φ l (Function.update x k (x k+t•v) l)) hk,Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  rw [hEq,deriv_const_mul_field,deriv_mul_const_field]
  ring

#print axioms actual_london_ground_product_slope
#print axioms actual_london_pair_product_slope_left
#print axioms actual_london_pair_product_slope_right
#print axioms actual_london_pair_product_slope_spectator
end
end LondonLower
