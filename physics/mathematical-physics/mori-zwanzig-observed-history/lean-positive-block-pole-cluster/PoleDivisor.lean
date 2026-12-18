import Mathlib.Topology.LocallyConstant.Basic
import PoleCount
import PoleRouche

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology

theorem sphere_acc_closedBall {c z : ℂ} {R : ℝ} (hR : 0<R) (hz : z∈sphere c R) :
    AccPt z (𝓟 (closedBall c R)) := by
  apply accPt_principal_iff_clusterPt.mpr
  rw [← mem_closure_iff_clusterPt]
  have H : z∈closure (ball c R) := by rw [closure_ball c hR.ne.symm]; exact sphere_subset_closedBall hz
  apply closure_mono _ H
  intro w hw
  exact ⟨ball_subset_closedBall hw,fun h => by
    have E : w=z := h
    rw [E,mem_ball,mem_sphere.mp hz] at hw
    exact lt_irrefl _ hw⟩

def zeroCount (f : ℂ→ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  ∑ x ∈ ((MeromorphicOn.divisor f (closedBall c R)).finiteSupport (isCompact_closedBall c R)).toFinset,
    (MeromorphicOn.divisor f (closedBall c R) x).toNat

theorem exact_argument_count (f : ℂ→ℂ) (c : ℂ) {R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hn : ∀ z∈sphere c R, f z≠0) :
    (∮ z in C(c,R), deriv f z/f z) = (2*Real.pi*Complex.I)*(zeroCount f c R:ℂ) := by
  classical
  let B := closedBall c R
  let D := MeromorphicOn.divisor f B
  have dF : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  let s := dF.toFinset
  have hd (z : ℂ) : 0≤D z := (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf) z
  have horder : ∀ z : B, meromorphicOrderAt f z ≠ ⊤ := by
    have hball : IsConnected B := ⟨⟨c,mem_closedBall_self hR.le⟩,
      (convex_closedBall c R).isPreconnected⟩
    apply (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hball).mp
    let w : ℂ := c+(R:ℂ)
    have hw : w∈sphere c R := by
      rw [mem_sphere,dist_eq_norm]
      simpa [w,abs_of_pos hR] using (show ‖(R:ℂ)‖ = R by simp [abs_of_pos hR])
    have H := hf w (sphere_subset_closedBall hw)
    refine ⟨⟨w,sphere_subset_closedBall hw⟩,?_⟩
    rw [H.meromorphicOrderAt_eq, H.analyticOrderAt_eq_zero.mpr (hn w hw)]
    simp
  have hInside : ∀ z∈s, z∈ball c R := by
    intro z hz
    have hzS : z∈D.support := dF.mem_toFinset.mp hz
    have hzB := D.supportWithinDomain hzS
    rw [mem_ball]
    refine lt_of_le_of_ne (mem_closedBall.mp hzB) fun hdist => ?_
    have hD : D z = 0 := by
      have A := hf z hzB
      have Z := A.analyticOrderAt_eq_zero.mpr (hn z (mem_sphere.mpr hdist))
      unfold D
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn hzB,A.meromorphicOrderAt_eq,Z]
      simp
    exact hzS hD
  obtain ⟨v,hv,hv₀,he⟩ := hf.meromorphicOn.extract_zeros_poles horder dF
  let p := fun w : ℂ => (∏ i∈s,(w-i)^(D i).toNat)*v w
  have E : f =ᶠ[codiscreteWithin B] p := by
    filter_upwards [he] with z hz
    rw [hz,Function.FactorizedRational.finprod_eq_fun dF]
    change (∏ᶠ i, (z-i)^D i)*v z = p z
    have HS : Function.mulSupport (fun i : ℂ => (z-i)^D i) ⊆ ↑s := by
      intro i hi
      apply dF.mem_toFinset.mpr
      intro h
      exact hi (by change (z-i)^D i = 1; rw [h,zpow_zero])
    rw [finprod_eq_prod_of_mulSupport_subset _ HS]
    unfold p
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Int.toNat_of_nonneg (hd i),zpow_natCast]
    simp only [Int.toNat_natCast]
  have HE : EqOn (fun z => deriv f z/f z) (fun z => deriv p z/p z) (sphere c R) := by
    intro z hz
    have hfz := hf z (sphere_subset_closedBall hz)
    have hpz : AnalyticAt ℂ p z := by
      change AnalyticAt ℂ (fun w => (∏ i∈s,(w-i)^(D i).toNat)*v w) z
      apply AnalyticAt.mul _ (hv z (sphere_subset_closedBall hz))
      apply Finset.analyticAt_fun_prod
      intro i _
      exact (analyticAt_id.sub analyticAt_const).pow _
    have Eq := hfz.meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin hpz.meromorphicAt
      (sphere_subset_closedBall hz) (sphere_acc_closedBall hR hz) E
    have H := (hfz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hpz.continuousAt).1 Eq
    change deriv f z/f z = deriv p z/p z
    rw [H.deriv_eq,H.eq_of_nhds]
  rw [circleIntegral.integral_congr hR.le HE]
  have F := contour_integral_factorization s id (fun i => (D i).toNat) c hR hInside v hv (fun z hz => hv₀ ⟨z,hz⟩)
  change (∮ z in C(c,R), deriv p z/p z) = _ at F
  rw [F]
  unfold zeroCount
  push_cast
  rfl

#print axioms exact_argument_count
end MZPoleCluster

namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology

theorem strict_rouche_count {f g : ℂ → ℂ} (c : ℂ) {R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (H : ∀ z∈sphere c R, ‖g z-f z‖ < ‖f z‖) :
    zeroCount g c R = zeroCount f c R := by
  have hf₀ z (hz : z∈sphere c R) : f z≠0 := by
    intro E
    have := H z hz
    rw [E,norm_zero] at this
    exact (not_lt_of_ge (norm_nonneg _)) this
  have hg₀ z (hz : z∈sphere c R) : g z≠0 := by
    intro E
    have := H z hz
    simpa [E] using this
  have K := log_derivative_difference_on_circle c hR.le
    (hf.mono sphere_subset_closedBall) (hg.mono sphere_subset_closedBall) H
  rw [exact_argument_count g c hR hg hg₀,exact_argument_count f c hR hf hf₀] at K
  exact_mod_cast mul_left_cancel₀ (by simp [Real.pi_ne_zero,Complex.I_ne_zero] :
    (2*(Real.pi:ℂ)*Complex.I) ≠ 0) K

theorem contour_count_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X→ℂ→ℂ) (c : ℂ) {R : ℝ} (hR : 0<R)
    (hAna : ∀ x, AnalyticOnNhd ℂ (F x) (closedBall c R))
    (hC : Continuous (fun (p : X × ℂ) => F p.1 p.2))
    (hNz : ∀ x z, z∈sphere c R → F x z≠0) (x y : X) :
    zeroCount (F x) c R = zeroCount (F y) c R := by
  have hLoc : IsLocallyConstant (fun t => zeroCount (F t) c R) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have H : ∀ᶠ u in 𝓝 t, ∀ z∈sphere c R, ‖F u z-F t z‖<‖F t z‖ := by
      apply (isCompact_sphere c R).eventually_forall_of_forall_eventually
      intro z hz
      let f : (X × ℂ) → ℝ := fun p => ‖F p.1 p.2-F t p.2‖
      let g : (X × ℂ) → ℝ := fun p => ‖F t p.2‖
      have hFt : Continuous (fun (p : X × ℂ) => F t p.2) :=
        hC.comp (continuous_const.prodMk continuous_snd)
      have hf : Continuous f := (hC.sub hFt).norm
      have hg : Continuous g := hFt.norm
      exact (hf.continuousAt.eventually_lt hg.continuousAt (show f (t,z)<g (t,z) by
        dsimp [f,g]; rw [sub_self,norm_zero]; exact norm_pos_iff.mpr (hNz t z hz)))
    exact H.mono fun u hu => strict_rouche_count c hR (hAna t) (hAna u) hu
  exact hLoc.apply_eq_of_preconnectedSpace x y

#print axioms strict_rouche_count
#print axioms contour_count_homotopy
end MZPoleCluster

namespace MZPoleCluster
open Set Filter Metric Complex Function
open scoped BigOperators Topology

theorem contour_count_homotopy_on_sphere {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X→ℂ→ℂ) (c : ℂ) {R : ℝ} (hR : 0<R)
    (hAna : ∀ x, AnalyticOnNhd ℂ (F x) (closedBall c R))
    (hC : Continuous (fun (p : X × sphere c R) => F p.1 p.2.val))
    (hNz : ∀ x z, z∈sphere c R → F x z≠0) (x y : X) :
    zeroCount (F x) c R = zeroCount (F y) c R := by
  have hLoc : IsLocallyConstant (fun t => zeroCount (F t) c R) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    haveI : CompactSpace (sphere c R) := isCompact_iff_compactSpace.mp (isCompact_sphere c R)
    have H : ∀ᶠ u in 𝓝 t, ∀ z : sphere c R, ‖F u z-F t z‖<‖F t z‖ := by
      have HH : ∀ᶠ u in 𝓝 t, ∀ z ∈ (univ : Set (sphere c R)), ‖F u z-F t z‖<‖F t z‖ := by
        apply isCompact_univ.eventually_forall_of_forall_eventually
        intro z _
        let f : (X × sphere c R) → ℝ := fun p => ‖F p.1 p.2.val-F t p.2.val‖
        let g : (X × sphere c R) → ℝ := fun p => ‖F t p.2.val‖
        have hFt : Continuous (fun (p : X × sphere c R) => F t p.2.val) :=
          hC.comp (continuous_const.prodMk continuous_snd)
        have hf : Continuous f := (hC.sub hFt).norm
        have hg : Continuous g := hFt.norm
        exact (hf.continuousAt.eventually_lt hg.continuousAt (show f (t,z)<g (t,z) by
          dsimp [f,g]; rw [sub_self,norm_zero]; exact norm_pos_iff.mpr (hNz t z z.property)))
      exact HH.mono fun u h => fun z => h z (mem_univ _)
    exact H.mono fun u hu => strict_rouche_count c hR (hAna t) (hAna u) (fun z hz => hu ⟨z,hz⟩)
  exact hLoc.apply_eq_of_preconnectedSpace x y

#print axioms contour_count_homotopy_on_sphere
end MZPoleCluster
