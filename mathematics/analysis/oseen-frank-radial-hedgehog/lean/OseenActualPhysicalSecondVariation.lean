import OseenActualVariationSupport
import OseenActualCompactTimeIntegral
import OseenActualHessianIntegral
open MeasureTheory Set Filter
noncomputable section
namespace OseenStability

def energyDifference (k:V) (v:V→V) (t:ℝ):ℝ :=
  ∫ x in supportK v,variationDifference k v (t,x)

theorem variationDifference_timeJet (k:V) (v:V→V) (x:V) (hx:x≠0) :
    JetAtZero (fun t=>variationDifference k v (t,x)) 0 (4*k 0*D v x/radius x) (secondDensity k v x) := by
  have h:=actual_density_timeJet k v x hx
  have h' := h.sub (jet_const (variationDensity k v 0 x))
  have hv:=h.value
  convert h' using 1
  · change 0=k 0*(2/radius x)^2-variationDensity k v 0 x
    rw [hv];ring
  · ring
  · ring

theorem actual_time_density_derivative (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (x:V) (hx:x≠0) :
    timePD (variationDifference k v) (0,x)=4*k 0*D v x/radius x := by
  have hF:=actual_variation_difference_smooth k v h hs
  exact (actual_timePD _ (hF.of_le (by norm_num)) 0 x).unique (variationDifference_timeJet k v x hx).first

theorem actual_time_density_secondDerivative (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (x:V) (hx:x≠0) :
    timePD (timePD (variationDifference k v)) (0,x)=secondDensity k v x := by
  have hF:=actual_variation_difference_smooth k v h hs
  have he:deriv (fun t=>variationDifference k v (t,x)) =
      fun t=>timePD (variationDifference k v) (t,x) :=
    funext (fun t=>(actual_timePD _ (hF.of_le (by norm_num)) t x).deriv)
  have hh:=(variationDifference_timeJet k v x hx).second
  rw [he] at hh
  exact (actual_timePD _ (timePD_smooth _ hF) 0 x).unique hh

theorem firstDensity_outside_zero (v:V→V) (x:V) (hx:x∉supportK v) : D v x/radius x=0 := by
  obtain ⟨_,hJ⟩:=outsideK_zero v x hx
  simp [D,hJ,tr]
theorem secondDensity_outside_zero (k:V) (v:V→V) (x:V) (hx:x∉supportK v) : secondDensity k v x=0 := by
  obtain ⟨hv,hJ⟩:=outsideK_zero v x hx
  simp [secondDensity,splaySecond,D,C,B,W,Z,radialQuotient,hv,hJ,tr,dot,curl,cross,matVec]

theorem actual_energy_firstVariation (k:V) (v:V→V) (h:tangentCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) :
    HasDerivAt (energyDifference k v) 0 0 := by
  have hF:=actual_variation_difference_smooth k v h.1 hs
  have hh:=compact_integral_timeDerivative _ _ (supportK_compact v h.1) (hF.of_le (by norm_num)) 0
  have he : (∫ x in supportK v,timePD (variationDifference k v) (0,x))=0 := by
    calc
      _ = ∫ x in supportK v,4*k 0*D v x/radius x := by
        apply setIntegral_congr_fun (supportK_compact v h.1).measurableSet
        intro x hx
        have hx':x≠0:=by intro he;subst x;exact supportK_avoidOrigin v h.1 hx
        exact actual_time_density_derivative k v h.1 hs x hx'
      _ = 4*k 0*(∫ x in supportK v,D v x/radius x) := by
        simp_rw [mul_div_assoc];rw [integral_const_mul]
      _ = _ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (firstDensity_outside_zero v),actual_firstDensity_integral_zero v h,mul_zero]
  rw [he] at hh
  exact hh

theorem actual_energy_secondVariation (k:V) (v:V→V) (h:tangentCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) :
    HasDerivAt (deriv (energyDifference k v)) (2*Q k v) 0 := by
  have hF:=actual_variation_difference_smooth k v h.1 hs
  have hh:=compact_integral_secondDerivative _ _ (supportK_compact v h.1) hF 0
  have he : (∫ x in supportK v,timePD (timePD (variationDifference k v)) (0,x))=2*Q k v := by
    calc
      _ = ∫ x in supportK v,secondDensity k v x := by
        apply setIntegral_congr_fun (supportK_compact v h.1).measurableSet
        intro x hx
        have hx':x≠0:=by intro he;subst x;exact supportK_avoidOrigin v h.1 hx
        exact actual_time_density_secondDerivative k v h.1 hs x hx'
      _ = _ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (secondDensity_outside_zero k v),actual_secondDensity_integral k v h]
  rw [he] at hh
  exact hh

theorem actual_strict_secondVariation (k:V) (hk:∀ i,0<k i) (hm:0<8*(k 1-k 0)+k 2)
    (v:V→V) (h:tangentCore v) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (hv:v≠0) :
    HasDerivAt (energyDifference k v) 0 0 ∧
    ∃ a>0,HasDerivAt (deriv (energyDifference k v)) a 0 := by
  refine ⟨actual_energy_firstVariation k v h hs,2*Q k v,?_,actual_energy_secondVariation k v h hs⟩
  have hh:=actual_compact_tangent_Q_positive k hk hm v h hv
  linarith
#print axioms actual_energy_firstVariation
#print axioms actual_energy_secondVariation
#print axioms actual_strict_secondVariation
end OseenStability
