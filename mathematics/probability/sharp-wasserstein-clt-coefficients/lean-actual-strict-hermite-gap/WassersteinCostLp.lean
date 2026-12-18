import WassersteinGaussianCost
import WassersteinVectorLp

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

def unscaledHermite (z : ℝ×ℝ) : E2 := E2mk (hermiteScalar z.1) (hermiteScalar z.2)
def jetVector (f g : ℝ→ℝ) (z : ℝ×ℝ) : E2 := E2mk (jetPhysX f g z) (jetPhysY f g z)

theorem norm_pow_pair (x y p : ℝ) : ‖E2mk x y‖^p = (x^2+y^2)^(p/2) := by
  rw [E2_norm,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem unscaledHermite_memLp (p : ℝ≥0∞) (h1 : 1≤p) (ht : p≠∞) :
    MemLp unscaledHermite p gaussian2 := by
  have ha : hermiteA ≠ 0 := (show 0<hermiteA by unfold hermiteA; positivity).ne'
  have H := (polynomialVelocity_memLp p h1 ht).const_smul (hermiteA⁻¹)
  convert H using 1
  funext z
  apply WithLp.ofLp_injective
  simp [unscaledHermite, polynomialVelocity, hermiteDisplacement,hermiteScalar,←mul_assoc,ha]

theorem gaussianHermiteCost_integrable (p : ℝ) (hp : 2<p) :
    Integrable (fun z : ℝ×ℝ => (normQ z.1 z.2)^(p/2)) gaussian2 := by
  have p1 : 1≤ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have H := (unscaledHermite_memLp _ p1 ENNReal.ofReal_ne_top).integrable_norm_rpow
    (by exact (lt_of_lt_of_le zero_lt_one p1).ne') ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal (by linarith : 0≤p),unscaledHermite,norm_pow_pair,normQ] using H

theorem cost_norm_pow (p b : ℝ) (f g : ℝ→ℝ) (z : ℝ×ℝ) :
    ‖unscaledHermite z + b • jetVector f g z‖ ^p =
      affineCost p (hermiteScalar z.1) (hermiteScalar z.2)
        (jetPhysX f g z) (jetPhysY f g z) b := by
  rw [show unscaledHermite z + b • jetVector f g z =
    E2mk (hermiteScalar z.1+b*jetPhysX f g z) (hermiteScalar z.2+b*jetPhysY f g z) from rfl]
  exact norm_pow_pair _ _ _

end HermiteGap

namespace HermiteGap
open Set Filter
open scoped ENNReal Topology

theorem bounded_jet_memLp (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) (δ : ℝ) (hδ : 0<δ) (hd : δ<1/2)
    (hf0 : ∀ y∉Icc δ (1-δ), f y=0 ∧ deriv f y=0)
    (hg0 : ∀ x∉Icc δ (1-δ), g x=0 ∧ deriv g x=0) (p : ℝ≥0∞) :
    MemLp (jetVector f g) p gaussian2 := by
  have h1 : δ ∈ Ioo (0:ℝ) 1 := ⟨hδ,by linarith⟩
  have h2 : 1-δ ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨M,hM,H⟩ := compact_jet_bounds f g hf hg hdf hdg δ (1-δ) δ (1-δ)
    h1 h2 h1 h2 hf0 hg0
  have hJ := jetPhys_continuous f g hf hg hdf hdg
  have c : Continuous (jetVector f g) := by
    unfold jetVector E2mk
    have := hJ.1
    have := hJ.2
    fun_prop
  refine (memLp_const (2*M)).mono' c.aestronglyMeasurable (.of_forall fun z => ?_)
  change ‖E2mk (jetPhysX f g z) (jetPhysY f g z)‖≤2*M
  apply (E2_norm_le_add _ _).trans
  obtain ⟨H1,H2⟩ | ⟨_,_,H1,H2⟩ := H z
  · simp [H1,H2,hM]
  · simp only [Real.norm_eq_abs]
    linarith

theorem eLpNorm_lt_of_integrated_cost_lt {U V : (ℝ×ℝ)→E2} (p : ℝ) (hp : 0<p)
    (hU : MemLp U (ENNReal.ofReal p) gaussian2) (hV : MemLp V (ENNReal.ofReal p) gaussian2)
    (h : (∫ z, ‖U z‖^p ∂gaussian2)<∫ z, ‖V z‖^p ∂gaussian2) :
    eLpNorm U (ENNReal.ofReal p) gaussian2 < eLpNorm V (ENNReal.ofReal p) gaussian2 := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hn : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have I {F : (ℝ×ℝ)→E2} (hF : MemLp F (ENNReal.ofReal p) gaussian2) :
      (∫⁻ z, ‖F z‖ₑ ^ p ∂gaussian2) = ENNReal.ofReal (∫ z, ‖F z‖^p ∂gaussian2) := by
    have H := hF.integrable_norm_rpow h0 hn
    rw [ENNReal.toReal_ofReal hp.le] at H
    rw [ofReal_integral_eq_lintegral_ofReal H (.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  rw [eLpNorm_eq_lintegral_rpow_enorm h0 hn,eLpNorm_eq_lintegral_rpow_enorm h0 hn, ENNReal.toReal_ofReal hp.le,
    I hU,I hV]
  apply ENNReal.rpow_lt_rpow _ (one_div_pos.mpr hp)
  apply (ENNReal.ofReal_lt_ofReal_iff _).mpr h
  exact lt_of_le_of_lt (integral_nonneg (fun _ => by positivity)) h

end HermiteGap
