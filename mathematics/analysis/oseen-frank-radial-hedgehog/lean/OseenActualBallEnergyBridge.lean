import OseenActualPhysicalSecondVariation
import OseenActualMainTheorem
open MeasureTheory Set Filter
noncomputable section
namespace OseenStability

theorem radial_original_eq : radial=OseenRecovery.radialCartesian := rfl
theorem radius_original_eq : radius=OseenRecovery.radius := rfl
def Ball : Set V := OseenRecovery.euclideanUnitBall

theorem actual_gradient_matrix (v:V→V) (x:V) (h:DifferentiableAt ℝ v x) :
    jet v x=OseenRecovery.linearMatrix (fderiv ℝ v x) := by
  funext i j
  have hh := (hasFDerivAt_apply (𝕜:=ℝ) i (v x)).comp x h.hasFDerivAt
  unfold jet pd OseenRecovery.linearMatrix basis
  rw [show fderiv ℝ (fun y=>v y i) x = _ from hh.fderiv]
  rfl

theorem radial_original_gradient (x:V) (hx:x≠0) : jet radial x=OseenRecovery.radialGradient x := by
  rw [radial_original_eq]
  exact actual_gradient_matrix _ _ (OseenRecovery.radialCartesian_diff x (radius_pos x hx).ne')

theorem normalized_zeroTime (e v:V) : normalized e v 0=e := by
  funext i;simp [normalized,normalizer]
theorem normalizedJ_zeroTime (e v:V) (E J:M) : normalizedJ e v E J 0=E := by
  funext i j;simp [normalizedJ,normalizer]

theorem density_zeroTime (k:V) (v:V→V) (x:V) :
    variationDensity k v 0 x=frankDensity k (radial x) (jet radial x) := by
  simp [variationDensity,actualVariation,actualVariationJet,normalized_zeroTime,normalizedJ_zeroTime]

def kBasis (i:Fin 3):V:=Pi.single i 1

theorem variation_diff_integrable (k:V) (v:V→V) (h:compactCore v) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (t:ℝ):
    Integrable (fun x=>variationDifference k v (t,x)) := by
  have hc:Continuous (fun x=>variationDifference k v (t,x)) :=
    (actual_variation_difference_smooth k v h hs).continuous.comp (continuous_const.prodMk continuous_id)
  have hh : HasCompactSupport (fun x=>variationDifference k v (t,x)) := by
    apply (supportK_compact v h).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (supportK_compact v h).isClosed
    intro x hx
    by_contra hnot
    exact hx (variationDifference_zero k v (t,x) hnot)
  exact hc.integrable_of_hasCompactSupport hh

theorem baseDensity_integrable (k:V) (v:V→V) :
    IntegrableOn (variationDensity k v 0) Ball volume := by
  have hh:=OseenRecovery.radialPenaltyIntegrable
  have hi : IntegrableOn (fun x=>k 0*OseenRecovery.radialPenalty x) Ball volume := hh.const_mul _
  apply hi.congr
  filter_upwards [OseenRecovery.nonzeroAEBall] with x hx
  rw [density_zeroTime,frankDensity,radial_jet_trace x hx,radial_jet_curl x hx]
  simp [dot,cross,OseenRecovery.radialPenalty,radius_original_eq,div_eq_mul_inv]
  ring
  simp

theorem variationDensity_integrable (k:V) (v:V→V) (h:compactCore v) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (t:ℝ):
    IntegrableOn (variationDensity k v t) Ball volume := by
  have hi:IntegrableOn (fun x=>variationDifference k v (t,x)) Ball volume :=
    (variation_diff_integrable k v h hs t).integrableOn
  have he:(fun x=>variationDifference k v (t,x)+variationDensity k v 0 x)=variationDensity k v t := by
    funext x;unfold variationDifference;ring
  have hsum:=hi.add (baseDensity_integrable k v)
  change IntegrableOn (fun x=>variationDifference k v (t,x)+variationDensity k v 0 x) Ball volume at hsum
  rwa [he] at hsum

theorem ball_energy_density_difference (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (hK:supportK v⊆Ball) (t:ℝ):
    energyDifference k v t = (∫ x in Ball,variationDensity k v t x)-(∫ x in Ball,variationDensity k v 0 x) := by
  have he:(∫ x in supportK v,variationDifference k v (t,x))=∫ x,variationDifference k v (t,x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>variationDifference_zero k v (t,x) hx)
  have hb:(∫ x in Ball,variationDifference k v (t,x))=∫ x,variationDifference k v (t,x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>variationDifference_zero k v (t,x) (fun h=>hx (hK h)))
  unfold energyDifference
  rw [he,←hb]
  exact integral_sub (variationDensity_integrable k v h hs t) (baseDensity_integrable k v)

theorem frank_energy_eq_density (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (t:ℝ) :
    OseenRecovery.frankEnergy (actualVariation v t) (actualVariationJet v t) k =
      ∫ x in Ball,variationDensity k v t x := by
  have hS:=variationDensity_integrable (kBasis 0) v h hs t
  have hT:=variationDensity_integrable (kBasis 1) v h hs t
  have hB:=variationDensity_integrable (kBasis 2) v h hs t
  change IntegrableOn (fun x=>frankDensity (kBasis 0) (actualVariation v t x) (actualVariationJet v t x)) Ball volume at hS
  change IntegrableOn (fun x=>frankDensity (kBasis 1) (actualVariation v t x) (actualVariationJet v t x)) Ball volume at hT
  change IntegrableOn (fun x=>frankDensity (kBasis 2) (actualVariation v t x) (actualVariationJet v t x)) Ball volume at hB
  simp [frankDensity,kBasis,Pi.single_apply,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at hS hT hB
  unfold OseenRecovery.frankEnergy variationDensity frankDensity
  change (k 0*(∫ x in Ball,(tr (actualVariationJet v t x))^2)+
    k 1*(∫ x in Ball,(dot (actualVariation v t x) (curl (actualVariationJet v t x)))^2)+
    k 2*(∫ x in Ball,dot (cross (actualVariation v t x) (curl (actualVariationJet v t x))) (cross (actualVariation v t x) (curl (actualVariationJet v t x)))))=_
  calc
    _ = (∫ x in Ball,k 0*(tr (actualVariationJet v t x))^2+k 1*(dot (actualVariation v t x) (curl (actualVariationJet v t x)))^2)+
      (∫ x in Ball,k 2*dot (cross (actualVariation v t x) (curl (actualVariationJet v t x))) (cross (actualVariation v t x) (curl (actualVariationJet v t x)))) := by
        rw [integral_add (hS.const_mul _) (hT.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
    _ = _ := (integral_add ((hS.const_mul _).add (hT.const_mul _)) (hB.const_mul _)).symm

theorem baseBall_energy (k:V) (v:V→V) :
    (∫ x in Ball,variationDensity k v 0 x)=16*Real.pi*k 0 := by
  have hi:=OseenRecovery.radialPenaltyIntegral
  have he: (∫ x in Ball,variationDensity k v 0 x)=∫ x in Ball,k 0*OseenRecovery.radialPenalty x := by
    apply integral_congr_ae
    filter_upwards [OseenRecovery.nonzeroAEBall] with x hx
    rw [density_zeroTime,frankDensity,radial_jet_trace x hx,radial_jet_curl x hx]
    simp [dot,cross,OseenRecovery.radialPenalty,radius_original_eq,div_eq_mul_inv]
    ring
    simp
  rw [he,integral_const_mul]
  change k 0*(∫ x in OseenRecovery.euclideanUnitBall,OseenRecovery.radialPenalty x)=_
  rw [hi];ring

theorem original_ball_energy_identity (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (hK:supportK v⊆Ball) (t:ℝ) :
    OseenRecovery.frankEnergy (actualVariation v t) (actualVariationJet v t) k =
      16*Real.pi*k 0+energyDifference k v t := by
  rw [frank_energy_eq_density k v h hs t,ball_energy_density_difference k v h hs hK t,baseBall_energy]
  ring

#print axioms original_ball_energy_identity
end OseenStability
