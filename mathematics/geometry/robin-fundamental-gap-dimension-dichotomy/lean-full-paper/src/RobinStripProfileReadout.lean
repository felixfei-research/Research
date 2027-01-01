import RobinStripAE
import RobinRankOneFiberLimit
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
def stripCos (k t:ℝ):=cos (k*(t-1/2))
def stripCosMass (k:ℝ):=∫ t in Ioo (0:ℝ) 1,(stripCos k t)^2
theorem strip_cos_mass_pos {k:ℝ} (hk:0≤k) (hk':k≤π):0<stripCosMass k := by
  have hC:Continuous (fun t=>(stripCos k t)^2):=by unfold stripCos;fun_prop
  have hI:IntegrableOn (fun t=>(stripCos k t)^2) (Ioo (0:ℝ) 1) volume:=
    hC.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold stripCosMass
  apply (integral_pos_iff_support_of_nonneg (fun t=>sq_nonneg (stripCos k t)) hI).2
  have hS:Ioo (0:ℝ) 1⊆Function.support (fun t=>(stripCos k t)^2):=by
    intro t ht
    have hP:0<stripCos k t:=by
      unfold stripCos
      simpa using (strip_mode_positive (a:=0) (b:=0) (x:=0) hk hk' (by simpa using ht.1) (by simpa using ht.2))
    exact (sq_pos_of_pos hP).ne'
  apply lt_of_lt_of_le _ (measure_mono hS)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo]
  norm_num
def stripProfile (J:Set ℝ) (a b k:ℝ) (V:Point 2→ℝ) (x:ℝ):=
  J.indicator (fun x=>(∫ t in Ioo (0:ℝ) 1,V (stripCoordinates a b (x,t))*stripCos k t)/stripCosMass k) x
theorem strip_profile_measurable {J:Set ℝ} (hJ:MeasurableSet J) (a b k:ℝ) {V:Point 2→ℝ} (hV:Measurable V):Measurable (stripProfile J a b k V) := by
  unfold stripProfile
  apply Measurable.indicator _ hJ
  apply Measurable.div_const
  have H:Measurable (fun p:ℝ×ℝ=> V (stripCoordinates a b p)*stripCos k p.2):=
    (hV.comp (stripCoordinates a b).measurable).mul ((show Continuous (stripCos k) by unfold stripCos;fun_prop).measurable.comp measurable_snd)
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo (0:ℝ) 1))).measurable
theorem strip_profile_rank (J:Set ℝ) (a b k:ℝ) {V:Point 2→ℝ} (hk:0≤k) (hk':k≤π)
    (A:ℝ→ℝ)
    (h:∀ᵐ x ∂(volume:Measure ℝ),x∈J→∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→
      V (planeCart x y)=A x*stripMode a b k (planeCart x y)) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈J→stripProfile J a b k V x=A x := by
  filter_upwards [h] with x hx hX
  have H:= (measurePreserving_add_left (volume:Measure ℝ) (a*x+b)).quasiMeasurePreserving.ae (hx hX)
  have hEq:(∫ t in Ioo (0:ℝ) 1,V (stripCoordinates a b (x,t))*stripCos k t)=
      ∫ t in Ioo (0:ℝ) 1,A x*(stripCos k t)^2 :=by
    apply integral_congr_ae
    have H':∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),a*x+b+t∈Ioo (a*x+b) (a*x+b+1)→
      V (planeCart x (a*x+b+t))=A x*stripMode a b k (planeCart x (a*x+b+t)):=
      ae_mono Measure.restrict_le_self H
    filter_upwards [H',ae_restrict_mem measurableSet_Ioo] with t ht hT
    have hY:a*x+b+t∈Ioo (a*x+b) (a*x+b+1):=⟨by linarith [hT.1],by linarith [hT.2]⟩
    have hV:=ht hY
    rw [strip_coordinates_apply,hV]
    unfold stripMode stripCos
    rw [planeCart_x,planeCart_y,show a*x+b+t-(a*x+b+1/2)=t-1/2 by ring]
    ring
  rw [stripProfile,indicator_of_mem hX,hEq,integral_const_mul]
  exact mul_div_cancel_right₀ _ (strip_cos_mass_pos hk hk').ne'
#print axioms strip_cos_mass_pos
#print axioms strip_profile_measurable
#print axioms strip_profile_rank
end RobinFull
