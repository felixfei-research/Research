import RobinStripProfileReadout
import RobinLocalizedMassSupport
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
def stripCosCut (k:ℝ):ℝ→ℝ:=(Ioo (0:ℝ) 1).indicator (stripCos k)
theorem strip_mass_inside_support (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (u:∀ n,H1 (localizedRegion (K n) (β n) (hβ n)))
    (J:Set ℝ) (a b:ℝ)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (u n) z) atTop (𝓝 (V z)))
    (hOutside:∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∉J→V z=0):
    ∀ᵐ z ∂(volume:Measure (Point 2)),z∉limitStrip J a b→V z=0 := by
  have hE:=ae_all_iff.mpr (fun n=>zero_extend_ae (localizedRegion (K n) (β n) (hβ n)) (H1Mass (localizedRegion (K n) (β n) (hβ n)) (u n)))
  filter_upwards [hV,hE,hOutside,limit_strip_indicator_ae K β hβ J a b hS hR hF] with z hz he hO hI hZ
  by_cases hx:euclideanX z∈J
  · have h0:∀ᶠ n in atTop,globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (u n) z=0:=by
      filter_upwards [hI hx] with n hn
      have hNot:z∉(localizedRegion (K n) (β n) (hβ n)).carrier:=fun hz=>hZ (hn.mp hz)
      have H:=he n
      change globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (u n) z=
        (localizedRegion (K n) (β n) (hβ n)).carrier.indicator (H1Mass (localizedRegion (K n) (β n) (hβ n)) (u n)) z at H
      rw [H,indicator_of_notMem hNot]
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' (h0.mono fun n hn=>hn.symm))
  · exact hO hx
theorem strip_rank_global (J:Set ℝ) (hJ:MeasurableSet J) (a b k:ℝ) (V:Point 2→ℝ) (hV:Measurable V)
    (hk:0≤k) (hk':k≤π) (A:ℝ→ℝ)
    (hA:∀ᵐ x ∂(volume:Measure ℝ),x∈J→∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→
      V (planeCart x y)=A x*stripMode a b k (planeCart x y))
    (hOut:∀ᵐ z ∂(volume:Measure (Point 2)),z∉limitStrip J a b→V z=0):
    ∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=stripProfile J a b k V p.1*stripCosCut k p.2 := by
  have hP:=strip_profile_rank J a b k hk hk' A hA
  have hO:= (strip_coordinates_preserving a b).quasiMeasurePreserving.ae hOut
  have hCos:Measurable (stripCosCut k):=(show Continuous (stripCos k) by unfold stripCos;fun_prop).measurable.indicator measurableSet_Ioo
  have hM:MeasurableSet {p:ℝ×ℝ|V (stripCoordinates a b p)=stripProfile J a b k V p.1*stripCosCut k p.2}:=
    measurableSet_eq_fun (hV.comp (stripCoordinates a b).measurable)
      (((strip_profile_measurable hJ a b k hV).comp measurable_fst).mul (hCos.comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae hM).2
  filter_upwards [hA,hP,Measure.ae_ae_of_ae_prod hO] with x hx hP hO
  by_cases hX:x∈J
  · have H:= (measurePreserving_add_left (volume:Measure ℝ) (a*x+b)).quasiMeasurePreserving.ae (hx hX)
    filter_upwards [H,hO] with t ht hO
    by_cases hT:t∈Ioo (0:ℝ) 1
    · have hY:a*x+b+t∈Ioo (a*x+b) (a*x+b+1):=⟨by linarith [hT.1],by linarith [hT.2]⟩
      rw [strip_coordinates_apply,ht hY,hP hX,stripCosCut,indicator_of_mem hT]
      unfold stripMode stripCos
      rw [planeCart_x,planeCart_y,show a*x+b+t-(a*x+b+1/2)=t-1/2 by ring]
    · have hN:stripCoordinates a b (x,t)∉limitStrip J a b:=fun h=>hT ((strip_coordinates_mem J a b x t).mp h).2
      rw [hO hN,stripCosCut,indicator_of_notMem hT,mul_zero]
  · filter_upwards [hO] with t ht
    have hN:stripCoordinates a b (x,t)∉limitStrip J a b:=fun h=>hX ((strip_coordinates_mem J a b x t).mp h).1
    rw [ht hN,stripProfile,indicator_of_notMem hX,zero_mul]
#print axioms strip_mass_inside_support
#print axioms strip_rank_global
end RobinFull
