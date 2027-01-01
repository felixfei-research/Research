import RobinLocalizedEndpointIdentity
import RobinStripAE
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def stripEndpointBulkWeight (J:Set ℝ) (a b:ℝ) (g:ℝ→ℝ):Point 2→ℝ:=
  (limitStrip J a b).indicator (fun z=>2*g (euclideanX z))
def stripEndpointDerivWeight (J:Set ℝ) (a b:ℝ) (g:ℝ→ℝ):Point 2→ℝ:=
  (limitStrip J a b).indicator (fun z=>g (euclideanX z)*(2*(euclideanY z-(a*euclideanX z+b))-1))
theorem strip_endpoint_weight_pointwise (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b:ℝ) {g:ℝ→ℝ} (hSupp:Function.support g⊆J)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b))) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),
      Tendsto (fun n=>(localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedEndpointBulkWeight (K n) (β n) (hβ n) g) z)
        atTop (𝓝 (stripEndpointBulkWeight J a b g z)) ∧
      Tendsto (fun n=>(localizedRegion (K n) (β n) (hβ n)).carrier.indicator (localizedEndpointDerivWeight (K n) (β n) (hβ n) g) z)
        atTop (𝓝 (stripEndpointDerivWeight J a b g z)) := by
  filter_upwards [limit_strip_indicator_ae K β hβ J a b hS hR hF] with z hz
  let x:=euclideanX z
  let y:=euclideanY z
  by_cases hx:x∈J
  · have hW:Tendsto (fun n=>localizedWidth (K n) (β n) (hβ n) x) atTop (𝓝 1):=by
      have H:=(hR x hx).sub (hF x hx)
      simpa only [localized_width_eq_graphs,show a*x+b+1-(a*x+b)=1 by ring] using H
    have hA:Tendsto (fun n=>localizedEndpointBulkWeight (K n) (β n) (hβ n) g z) atTop (𝓝 (2*g x)):=by
      simpa [localizedEndpointBulkWeight,x] using (tendsto_const_nhds (x:=2*g x)).div hW one_ne_zero
    have hB:Tendsto (fun n=>localizedEndpointDerivWeight (K n) (β n) (hβ n) g z) atTop (𝓝 (g x*(2*(y-(a*x+b))-1))):=by
      have H:=((((tendsto_const_nhds (x:=2*y)).sub (hR x hx)).sub (hF x hx)).const_mul (g x)).div hW one_ne_zero
      convert H using 1 <;> simp [localizedEndpointDerivWeight,x,y] <;> ring <;> tauto
    by_cases hZ:z∈limitStrip J a b
    · have hMem:∀ᶠ n in atTop,z∈(localizedRegion (K n) (β n) (hβ n)).carrier:=(hz hx).mono fun n hn=>hn.mpr hZ
      constructor
      · rw [stripEndpointBulkWeight,indicator_of_mem hZ]
        exact hA.congr' (hMem.mono fun n hn=>(indicator_of_mem hn _).symm)
      · rw [stripEndpointDerivWeight,indicator_of_mem hZ]
        exact hB.congr' (hMem.mono fun n hn=>(indicator_of_mem hn _).symm)
    · have hNot:∀ᶠ n in atTop,z∉(localizedRegion (K n) (β n) (hβ n)).carrier:=(hz hx).mono fun n hn=>fun H=>hZ (hn.mp H)
      constructor
      · rw [stripEndpointBulkWeight,indicator_of_notMem hZ]
        exact tendsto_const_nhds.congr' (hNot.mono fun n hn=>(indicator_of_notMem hn _).symm)
      · rw [stripEndpointDerivWeight,indicator_of_notMem hZ]
        exact tendsto_const_nhds.congr' (hNot.mono fun n hn=>(indicator_of_notMem hn _).symm)
  · have hg:g (euclideanX z)=0:=Function.notMem_support.mp (fun h=>hx (hSupp h))
    have hZ:z∉limitStrip J a b:=fun h=>hx h.1
    rw [stripEndpointBulkWeight,indicator_of_notMem hZ,stripEndpointDerivWeight,indicator_of_notMem hZ]
    constructor <;> apply tendsto_const_nhds.congr <;> intro n
    · by_cases h:z∈(localizedRegion (K n) (β n) (hβ n)).carrier <;> simp [h,localizedEndpointBulkWeight,hg]
    · by_cases h:z∈(localizedRegion (K n) (β n) (hβ n)).carrier <;> simp [h,localizedEndpointDerivWeight,hg]
#print axioms strip_endpoint_weight_pointwise
end RobinFull
