import WassersteinQuarticFixedCut

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem scaled_cut_components (f g : ℝ→ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) (δ : ℝ) (δ0 : 0<δ) (δ1 : δ<1/2)
    (sf : ∀ x∉Ioo δ (1-δ), f x=0) (sg : ∀ x∉Ioo δ (1-δ), g x=0) :
    let X := fun z => quarticBeta*jetPhysX f g z
    let Y := fun z => quarticBeta*jetPhysY f g z
    Continuous X ∧ Continuous Y ∧ ∃ M≥0, ∀ z, |X z|≤M ∧ |Y z|≤M := by
  dsimp only
  have J := jetPhys_continuous f g hf.continuous hg.continuous hdf hdg
  refine ⟨continuous_const.mul J.1,continuous_const.mul J.2,?_⟩
  have δm : δ ∈ Ioo (0:ℝ) 1 := ⟨δ0,by linarith⟩
  have δn : 1-δ ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨M,M0,b⟩ := compact_jet_bounds f g hf.continuous hg.continuous hdf hdg
    δ (1-δ) δ (1-δ) δm δn δm δn (core_compact_bounds f hf hdf sf).2.2
    (core_compact_bounds g hg hdg sg).2.2
  have beta0 := quartic_beta_pos.le
  refine ⟨quarticBeta*M, by positivity,?_⟩
  intro z
  rcases b z with h | h
  · simp [h.1,h.2,mul_nonneg beta0 M0]
  · simpa only [abs_mul,abs_of_nonneg beta0] using
      And.intro (mul_le_mul_of_nonneg_left h.2.2.1 beta0)
        (mul_le_mul_of_nonneg_left h.2.2.2 beta0)

def trueCutVelocity (R : ℕ) : Plane → E2 :=
  polynomialVelocity + quarticBeta • quarticCutJet R

theorem true_cut_transport (R : ℕ)
    (hHigher : ∃ M : ℝ≥0, ∀ n, eLpNorm (quantileVelocity n) 5 (gaussianReal 0 1) ≤ M)
    (K : ℝ≥0∞) (hK : eLpNorm (trueCutVelocity R) 4 gaussian2 < K) :
    ∀ᶠ n in atTop, scaledActualWp 4 n < K := by
  have hJ := quartic_profile_three R
  have hS := support_profiles_three R
  let δ := quarticDelta R
  have hδ := quartic_delta_good R
  let f := quarticProfileNegL R
  let g := quarticProfileQ R
  let l := quarticProfileL R
  let A := physicalSequence f g hJ.2.2.1 hJ.2.1.1 quarticBeta
  let B := physicalSequence g l hJ.2.1.1 hJ.1.1 quarticBeta
  let T := fun n => A n ∘ B n
  have HA : CutFlow A (scaledCutJet f g) :=
    make_cut_flow f g hJ.2.2.1 hJ.2.1.1 hJ.2.2.2 hJ.2.1.2 δ hδ.1 hδ.2 hS.2.2 hS.2.1
  have HB : CutFlow B (scaledCutJet g l) :=
    make_cut_flow g l hJ.2.1.1 hJ.1.1 hJ.2.1.2 hJ.1.2 δ hδ.1 hδ.2 hS.2.1 hS.1
  obtain ⟨hX,hY,M,hM,bM⟩ := scaled_cut_components f g hJ.2.2.1 hJ.2.1.1 hJ.2.2.2 hJ.2.1.2
    δ hδ.1 hδ.2 hS.2.2 hS.2.1
  obtain ⟨hX',hY',_⟩ := scaled_cut_components g l hJ.2.1.1 hJ.1.1 hJ.2.1.2 hJ.1.2
    δ hδ.1 hδ.2 hS.2.1 hS.1
  have VM (u v : Plane→ℝ) (hu : Continuous u) (hv : Continuous v) :
      Measurable (fun z => E2mk (u z) (v z)) := by unfold E2mk; fun_prop
  have UM : Measurable (scaledCutJet f g) := VM _ _ hX hY
  have BM : Measurable (scaledCutJet g l) := VM _ _ hX' hY'
  have H : CutFlow T (scaledCutJet f g + scaledCutJet g l) :=
    cut_flow_compose A B _ _ HA HB BM _ _ hX hY (fun _ => rfl) M hM bM
  obtain ⟨D,D0,hD⟩ := H.bound
  obtain ⟨L,L0,hL⟩ := H.fix
  have H1 := change_of_input_error T (q := 5) (by norm_num : (1:ℝ≥0∞)≤4) (by norm_num) (by simp) hHigher H.pres
  have H2 := polynomial_shift_Lp T H.meas D L D0 L0 (by norm_num : (1:ℝ≥0∞)≤4) (by simp) hD hL
  have H3 := H.limit
  have Eq : trueCutVelocity R = polynomialVelocity + (scaledCutJet f g + scaledCutJet g l) := by
    funext z
    apply WithLp.ofLp_injective
    change (_ + quarticBeta * (_+_), _ + quarticBeta * (_+_)) = (_+(_+_),_+(_+_))
    congr 1
    · change (polynomialVelocity z).1+quarticBeta*(jetPhysX f g z+jetPhysX g l z) =
        (polynomialVelocity z).1+(quarticBeta*jetPhysX f g z+quarticBeta*jetPhysX g l z)
      ring
    · change (polynomialVelocity z).2+quarticBeta*(jetPhysY f g z+jetPhysY g l z) =
        (polynomialVelocity z).2+(quarticBeta*jetPhysY f g z+quarticBeta*jetPhysY g l z)
      ring
  have polyM : Measurable polynomialVelocity := by unfold polynomialVelocity hermiteDisplacement E2mk; fun_prop
  rw [Eq] at hK
  exact transport_limit_eventual_upper T _ 4 (by norm_num) H.meas (polyM.add (UM.add BM)) H.pres
    (transport_velocity_error T _ (by norm_num) H.meas (UM.add BM) H1 H2 H3) K hK

end HermiteGap
