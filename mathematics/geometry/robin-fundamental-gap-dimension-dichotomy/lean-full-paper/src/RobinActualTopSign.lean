import RobinActualRayleighMode
import RobinPlanarGroundSign
import RobinGenericSimpleSpectrum
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
set_option maxHeartbeats 2000000
theorem robin_actual_top_sign (K : CenteredRegion 2) {β μ : ℝ} (hβ : 0≤β) (hμ : 0<μ)
    (hMax : ∀ x : RobinEnergySpace K β,‖robinEnergyMass K β x‖^2≤μ*‖x‖^2)
    (x : RobinEnergySpace K β) (hx0 : x≠0) (hx : endoGram (robinEnergyMass K β) x=μ•x) :
    (∀ᵐ z ∂BulkMeasure K.region.carrier,0<robinEnergyMass K β x z) ∨
    (∀ᵐ z ∂BulkMeasure K.region.carrier,robinEnergyMass K β x z<0) := by
  let J := robinEnergyMass K β
  have hm : (BulkMeasure K.region.carrier) univ≠0 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (K.region.open_carrier.measure_pos volume K.region.nonempty).ne'
  have hPos (v : RobinEnergySpace K β) (hv : v≠0) (he : endoGram J v=μ•v)
      (hn : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤J v z) :
      ∀ᵐ z ∂BulkMeasure K.region.carrier,0<J v z :=
    robin_top_pos_mass K hβ hμ hv he hn
  change endoGram J x=μ•x at hx
  change (∀ᵐ z ∂BulkMeasure K.region.carrier,0<J x z) ∨ (∀ᵐ z ∂BulkMeasure K.region.carrier,J x z<0)
  obtain ⟨y,habs,hyRay⟩ := robin_abs_rayleigh K hβ hμ hMax x (robin_gram_rayleigh K hβ hμ x hx)
  have hyEig := robin_rayleigh_mode K hμ hMax y hyRay
  have hPlus : endoGram J (y+x)=μ•(y+x) := by rw [map_add,hyEig,hx,smul_add]
  have hMinus : endoGram J (y-x)=μ•(y-x) := by rw [map_sub,hyEig,hx,smul_sub]
  have hp : ∀ᵐ z ∂BulkMeasure K.region.carrier, 0≤J (y+x) z := by
    filter_upwards [Lp.coeFn_add (J y) (J x),absLp_ae (BulkMeasure K.region.carrier) (J x)] with z hz hza
    rw [map_add,hz,Pi.add_apply,habs,hza]
    linarith [neg_abs_le (J x z)]
  have hminus : ∀ᵐ z ∂BulkMeasure K.region.carrier, 0≤J (y-x) z := by
    filter_upwards [Lp.coeFn_sub (J y) (J x),absLp_ae (BulkMeasure K.region.carrier) (J x)] with z hz hza
    rw [map_sub,hz,Pi.sub_apply,habs,hza]
    exact sub_nonneg.mpr (le_abs_self _)
  have hCases : y+x=0 ∨ y-x=0 := by
    by_contra! hn
    have H1:=hPos (y+x) hn.1 hPlus hp
    have H2:=hPos (y-x) hn.2 hMinus hminus
    have hf : ∀ᵐ z ∂BulkMeasure K.region.carrier,False := by
      filter_upwards [H1,H2,Lp.coeFn_add (J y) (J x),Lp.coeFn_sub (J y) (J x),absLp_ae (BulkMeasure K.region.carrier) (J x)]
        with z h1 h2 h3 h4 h5
      rw [map_add,h3,Pi.add_apply,habs,h5] at h1
      rw [map_sub,h4,Pi.sub_apply,habs,h5] at h2
      by_cases h : 0≤J x z
      · rw [abs_of_nonneg h] at h2; linarith
      · rw [abs_of_neg (lt_of_not_ge h)] at h1; linarith
    have hzero := ae_iff.mp hf
    simp only [not_false_eq_true,Set.setOf_true] at hzero
    exact hm hzero
  rcases hCases with h | h
  · right
    have hyx : y=-x := eq_neg_of_add_eq_zero_left h
    have hY0 : y≠0 := by rw [hyx];exact neg_ne_zero.mpr hx0
    have hn : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤J y z := by
      rw [habs]
      filter_upwards [absLp_ae (BulkMeasure K.region.carrier) (J x)] with z hz
      rw [hz];exact abs_nonneg _
    have H := hPos y hY0 hyEig hn
    rw [hyx,map_neg] at H
    filter_upwards [H,Lp.coeFn_neg (J x)] with z hz hn
    rw [hn,Pi.neg_apply] at hz
    exact neg_pos.mp hz
  · left
    have hyx : y=x := sub_eq_zero.mp h
    have hn : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤J x z := by
      rw [←hyx,habs]
      filter_upwards [absLp_ae (BulkMeasure K.region.carrier) (J x)] with z hz
      rw [hz];exact abs_nonneg _
    exact hPos x hx0 hx hn

#print axioms robin_actual_top_sign
end RobinFull
