import WassersteinFinalUpper
import WassersteinTransportCost
import WassersteinPairedIID

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap

theorem allP_scaled_actual_gap (p : ℝ) (hp : 2<p)
    (bonis_scalar_higher_moment : ∃ q : ℝ≥0∞, ENNReal.ofReal p < q ∧ q≠⊤ ∧
      ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M) :
    ∃ c>0, ∃ K < eLpNorm polynomialVelocity (ENNReal.ofReal p) gaussian2,
      ∀ᶠ n in atTop, ENNReal.ofReal c ≤ scaledActualWp (ENNReal.ofReal p) n ∧
        scaledActualWp (ENNReal.ofReal p) n ≤ K := by
  obtain ⟨q,hpq,hqt,hMom⟩ := bonis_scalar_higher_moment
  let P := ENNReal.ofReal p
  have hP : 1≤P := by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hPt : P≠⊤ := ENNReal.ofReal_ne_top
  have hâ : 0<hermiteA := by unfold hermiteA; positivity
  obtain ⟨r,hr,δ,hδ,hd,F0,G0,b,hb,hstrict⟩ :=
    strict_gaussian_cost_variation p hp (gaussianHermiteCost_integrable p hp)
  let F := localBump localY r hr
  let G := localBump localX r hr
  let f : ℝ → ℝ := F
  let g : ℝ → ℝ := G
  have hf : Differentiable ℝ f := (F.contDiff : ContDiff ℝ 1 f).differentiable (by decide)
  have hg : Differentiable ℝ g := (G.contDiff : ContDiff ℝ 1 g).differentiable (by decide)
  have hdf : Continuous (deriv f) := bump_continuousDeriv F
  have hdg : Continuous (deriv g) := bump_continuousDeriv G
  obtain ⟨A,hA⟩ := bump_lipschitz F
  obtain ⟨B,hB⟩ := bump_lipschitz G
  let L := max A B
  have hLf : LipschitzWith L f := hA.weaken (le_max_left _ _)
  have hLg : LipschitzWith L g := hB.weaken (le_max_right _ _)
  have hMf (x : ℝ) : |f x|≤1 := by
    rw [abs_of_nonneg F.nonneg]; exact F.le_one
  have hMg (x : ℝ) : |g x|≤1 := by
    rw [abs_of_nonneg G.nonneg]; exact G.le_one
  let β := hermiteA*b
  have hβ : 0<β := mul_pos hâ hb
  let T := physicalSequence f g hf hg β
  have hTm n : Measurable (T n) := physicalSequence_meas f g hf hg β n
  obtain ⟨hPres, ⟨D,hD,hDel⟩, ⟨R,hR,hFix⟩⟩ :=
    physicalSequence_bounds f g hf hg β δ 1 hβ hδ (by linarith) L hLf hLg hMf hMg
      (fun x hx => (F0 x hx).1) (fun x hx => (G0 x hx).1)
  let W (z : Plane) := E2mk (β*jetPhysX f g z) (β*jetPhysY f g z)
  have hJ := jetPhys_continuous f g hf.continuous hg.continuous hdf hdg
  have hW : Measurable W := by
    unfold W E2mk
    have := hJ.1
    have := hJ.2
    fun_prop
  have hPoly : Measurable polynomialVelocity := by
    unfold polynomialVelocity E2mk hermiteDisplacement
    fun_prop
  have hV : MemLp (jetVector f g) P gaussian2 :=
    bounded_jet_memLp f g hf.continuous hg.continuous hdf hdg δ hδ hd
      (fun x hx => F0 x (fun h => hx ⟨h.1.le,h.2.le⟩))
      (fun x hx => G0 x (fun h => hx ⟨h.1.le,h.2.le⟩)) P
  have hBase := unscaledHermite_memLp P hP hPt
  have hPlus : MemLp (unscaledHermite + b • jetVector f g) P gaussian2 := hBase.add (hV.const_smul b)
  have hCost : eLpNorm (unscaledHermite + b • jetVector f g) P gaussian2 <
      eLpNorm unscaledHermite P gaussian2 := by
    apply eLpNorm_lt_of_integrated_cost_lt p (by linarith) hPlus hBase
    have H : (∫ z, ‖(unscaledHermite + b • jetVector f g) z‖ ^p ∂gaussian2) =
        ∫ z, affineCost p (hermiteScalar z.1) (hermiteScalar z.2)
          (jetPhysX f g z) (jetPhysY f g z) b ∂gaussian2 :=
      integral_congr_ae (.of_forall (cost_norm_pow p b f g))
    have Gc : (∫ z, ‖unscaledHermite z‖^p ∂gaussian2) =
        ∫ z, normQ z.1 z.2 ^ (p/2) ∂gaussian2 :=
      integral_congr_ae (.of_forall fun z => norm_pow_pair (hermiteScalar z.1) (hermiteScalar z.2) p)
    rw [H,Gc]
    exact hstrict
  have e₁ : polynomialVelocity + W = hermiteA • (unscaledHermite + b • jetVector f g) := by
    funext z
    apply WithLp.ofLp_injective
    change (hermiteA*(z.1^2-1)+β*jetPhysX f g z,hermiteA*(z.2^2-1)+β*jetPhysY f g z) =
      (hermiteA*((z.1^2-1)+b*jetPhysX f g z),hermiteA*((z.2^2-1)+b*jetPhysY f g z))
    dsimp [β]
    congr 1 <;> ring
  have e₂ : polynomialVelocity = hermiteA • unscaledHermite := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  have hFinal : eLpNorm (polynomialVelocity+W) P gaussian2 < eLpNorm polynomialVelocity P gaussian2 := by
    calc
      _ = ‖hermiteA‖ₑ * eLpNorm (unscaledHermite + b • jetVector f g) P gaussian2 := by rw [e₁,eLpNorm_const_smul]
      _ < ‖hermiteA‖ₑ * eLpNorm unscaledHermite P gaussian2 :=
        (ENNReal.mul_lt_mul_left (by simp [hâ.ne']) (by simp)).mpr hCost
      _ = _ := by rw [← eLpNorm_const_smul, ← e₂]
  obtain ⟨K,hK1,hK2⟩ := exists_between hFinal
  have H1 := change_of_input_error T hP hpq hqt hMom hPres
  have H2 := polynomial_shift_Lp T hTm D R hD hR hP hPt hDel hFix
  have H3 := sequence_drift_Lp f g hf hg hdf hdg β hβ P hP hPt D hD hDel
  have hT := transport_velocity_error T W hP hTm hW H1 H2 H3
  have hUpper := transport_limit_eventual_upper T (polynomialVelocity + W) P hP hTm (hPoly.add hW)
    hPres hT K hK1
  obtain ⟨c,hc,hlower⟩ := Wasserstein_positive_order P hP
  exact ⟨c,hc,K,hK2,(hlower.and hUpper).mono fun n h => ⟨h.1,h.2.le⟩⟩

end HermiteGap

namespace HermiteGap
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem actual_normalized_sum_Wasserstein_strict_gap (p : ℝ) (hp : 2<p)
    (bonis_scalar_higher_moment : ∃ q : ℝ≥0∞, ENNReal.ofReal p < q ∧ q≠⊤ ∧
      ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M) :
    let W := scaledActualWp (ENNReal.ofReal p)
    0 < liminf W atTop ∧ liminf W atTop ≤ limsup W atTop ∧
      limsup W atTop < ENNReal.ofReal hermiteA * eLpNorm unscaledHermite (ENNReal.ofReal p) gaussian2 := by
  obtain ⟨c,hc,K,hK,E⟩ := allP_scaled_actual_gap p hp bonis_scalar_higher_moment
  have e : polynomialVelocity = hermiteA • unscaledHermite := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  rw [e,eLpNorm_const_smul,Real.enorm_eq_ofReal hermiteA_nn] at hK
  exact ⟨(ENNReal.ofReal_pos.mpr hc).trans_le (le_liminf_of_le (by isBoundedDefault)
      (E.mono fun _ hn => hn.1)),
    liminf_le_limsup,
    (limsup_le_of_le (by isBoundedDefault) (E.mono fun _ hn => hn.2)).trans_lt hK⟩

end HermiteGap

namespace HermiteGap
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem actual_iid_Wasserstein_strict_gap (p : ℝ) (hp : 2<p)
    (bonis_scalar_higher_moment : ∃ q : ℝ≥0∞, ENNReal.ofReal p < q ∧ q≠⊤ ∧
      ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) q (gaussianReal 0 1) ≤ M) :
    let W (n : ℕ) := ENNReal.ofReal (Real.sqrt (n+1:ℕ)) *
      actualWasserstein (ENNReal.ofReal p) gaussian2 (pairedIID (n+1))
    0 < liminf W atTop ∧ liminf W atTop ≤ limsup W atTop ∧
      limsup W atTop < ENNReal.ofReal hermiteA * eLpNorm unscaledHermite (ENNReal.ofReal p) gaussian2 := by
  have e : scaledActualWp (ENNReal.ofReal p) = fun n : ℕ =>
      ENNReal.ofReal (Real.sqrt (n+1:ℕ)) *
        actualWasserstein (ENNReal.ofReal p) gaussian2 (pairedIID (n+1)) := by
    funext n
    simp [scaledActualWp,scale,explicit_paired_iid_law]
  simpa only [e] using actual_normalized_sum_Wasserstein_strict_gap p hp bonis_scalar_higher_moment

#print axioms actual_iid_Wasserstein_strict_gap

end HermiteGap
