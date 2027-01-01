import RobinStripTrialStrong
import RobinLocalizedTrialExist
import RobinGraphAELimitDerivatives
import RobinGraphSlopeReadout
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2200000
theorem localized_trial_seq (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (hJ:IsOpen J) (a b k:ℝ) {l t δ:ℝ} (hlt:l<t) (hδ:0<δ) (hIJ:Icc (l-δ) (t+δ)⊆J)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hSupp:tsupport g⊆Ioo l t)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (hK:∀ x∈J,Tendsto (fun n=>localizedModeFrequency (K n) (β n) (hβ n) x) atTop (𝓝 k))
    (hS':∀ n x,x∈Icc (l-δ) (t+δ)→localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (K n) (β n) (hβ n) x) :
    ∃ (v:∀ n,H1 (alignedRobinRegion (K n))) (V W:Lp ℝ 2 (volume:Measure (Point 2))),
      (V:Point 2→ℝ)=ᵐ[volume] stripTrialMass J a b k g ∧ (W:Point 2→ℝ)=ᵐ[volume] stripTrialAxial J a b k g ∧
      Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (v n))) atTop (𝓝 V) ∧
      Tendsto (fun n=>globalPartial (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (v n)) 0) atTop (𝓝 W) ∧
      (∀ n,let f:=fun x=>g ((x-localizedCenter (K n) (β n) (hβ n))/alignedLocalizationRadius (K n) (β n))/
          sqrt (alignedLocalizationRadius (K n) (β n)*alignedThickness (K n))
        let F:=localPhysicalTrial (K n) (β n) (localizedAxial (K n) (β n) (hβ n) l) (localizedAxial (K n) (β n) (hβ n) t) f
        Continuous F ∧ (H1Mass (alignedRobinRegion (K n)) (v n):Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion (K n)).carrier] F ∧
        (H1Trace (alignedRobinCentered (K n)) (v n):Point 2→ℝ)=ᵐ[alignedSurface (K n)] F ∧
        ∀ i:Fin 2,(partialMap (alignedRobinRegion (K n)).carrier i (v n).val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion (K n)).carrier]
          fun z=>lineDeriv ℝ F z (EuclideanSpace.single i 1)) ∧
      (∀ n,∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
        DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) x ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) x ∧
        |localizedGraphSlope (K n) (β n) (hβ n) 0 x|≤1/δ ∧ |localizedGraphSlope (K n) (β n) (hβ n) 1 x|≤1/δ) ∧
      (∀ i,∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
        Tendsto (fun n=>localizedGraphSlope (K n) (β n) (hβ n) i x) atTop (𝓝 a)) := by
  have hI:Icc l t⊆J:=fun x hx=>hIJ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hIS:Icc l t⊆Icc (l-δ) (t+δ):=fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨Lg,hLg⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hgc (hg.of_le (by simp) : ContDiff ℝ 1 g) le_rfl
  have H (n:ℕ):=localized_trial_exists (K n) (hβ n) hlt (fun s hs=>hS' n s (hIS hs)) (hW n) hLg hgc hSupp
  choose v L hL hm ht hp using H
  let f (n:ℕ) (x:ℝ):=g ((x-localizedCenter (K n) (β n) (hβ n))/alignedLocalizationRadius (K n) (β n))/
          sqrt (alignedLocalizationRadius (K n) (β n)*alignedThickness (K n))
  let D (n:ℕ):=localizedRegion (K n) (β n) (hβ n)
  let U (n:ℕ):=localizedLift (K n) (β n) (hβ n) (v n)
  have hSupp' (n:ℕ) (x:ℝ) (hx:x∉Icc (localizedAxial (K n) (β n) (hβ n) l) (localizedAxial (K n) (β n) (hβ n) t)):f n x=0:=by
    have hr:=aligned_localization_radius_pos (K n) (hβ n)
    have H: g ((x-localizedCenter (K n) (β n) (hβ n))/alignedLocalizationRadius (K n) (β n))=0:=by
      apply Function.notMem_support.mp
      intro H
      have hI':=hSupp (subset_tsupport _ H)
      apply hx
      unfold localizedAxial
      exact ⟨by have H':=(lt_div_iff₀ hr).mp hI'.1;linarith,by have H':=(div_lt_iff₀ hr).mp hI'.2;linarith⟩
    unfold f;rw [H,zero_div]
  have hMass (n:ℕ):(H1Mass (D n) (U n):Point 2→ℝ)=ᵐ[BulkMeasure (D n).carrier] localizedModeTrial (K n) (β n) (hβ n) g:=
    localized_mode_trial_mass (K n) (hβ n) (fun _=>rfl) (hSupp' n) (v n) (hm n)
  have hDA:=graph_ae_derivative_convergence K β hβ (l:=l-δ) (r:=t+δ) hδ (by linarith) hS' a b
    (fun x hx=>hR x (hIJ hx)) (fun x hx=>hF x (hIJ hx))
  have hDA':∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      (∀ n,DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) x ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) x) ∧
      Tendsto (fun n=>deriv (localizedRoof (K n) (β n) (hβ n)) x) atTop (𝓝 a) ∧
      Tendsto (fun n=>deriv (localizedFloor (K n) (β n) (hβ n)) x) atTop (𝓝 a):=by
    filter_upwards [hDA] with x hx hX
    apply hx
    convert hX using 1 <;> ring
  have hDer (n:ℕ):∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) x ∧ DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) x ∧
      |deriv (localizedRoof (K n) (β n) (hβ n)) x|≤1/δ ∧ |deriv (localizedFloor (K n) (β n) (hβ n)) x|≤1/δ:=by
    filter_upwards [hDA'] with x hx hX
    have H:=(hx hX).1 n
    have hs:x∈Icc ((l-δ)+δ) ((t+δ)-δ):=by convert Ioo_subset_Icc_self hX using 1 <;> ring
    exact ⟨H.1,H.2,localized_graph_deriv_bound (K n) (hβ n) hδ hs (hS' n) H.1 H.2⟩
  have hDL:∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      Tendsto (fun n=>deriv (localizedModeFrequency (K n) (β n) (hβ n)) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>deriv (localizedModeMidline (K n) (β n) (hβ n)) x) atTop (𝓝 a):=by
    filter_upwards [hDA'] with x hx hX
    have H:=hx hX
    exact localized_mode_derivative_limit K β hβ x a (Eventually.of_forall fun n=>hW n x (Ioo_subset_Icc_self hX))
      (Eventually.of_forall fun n=>(H.1 n).1) (Eventually.of_forall fun n=>(H.1 n).2) H.2.1 H.2.2
  have hD' (n:ℕ):∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      DifferentiableAt ℝ (localizedModeFrequency (K n) (β n) (hβ n)) x ∧ DifferentiableAt ℝ (localizedModeMidline (K n) (β n) (hβ n)) x:=by
    filter_upwards [hDA'] with x hx hX
    have H:=(hx hX).1 n
    exact ⟨(localized_mode_derivatives (K n) (hβ n) x (hW n x (Ioo_subset_Icc_self hX)) H.1 H.2).1,
      (localized_mode_derivatives (K n) (hβ n) x (hW n x (Ioo_subset_Icc_self hX)) H.1 H.2).2.1⟩
  have hSl (n:ℕ):∃ L:NNReal,LipschitzWith L (localizedClampedTrial (K n) (β n) (hβ n) l t g):=by
    have hLip:=localized_graph_trim_lip (K n) (hβ n) (a:=l-δ) (b:=t+δ) (show l-δ<t+δ by linarith) hδ (hS' n)
    have hE:Icc (l-δ+δ) (t+δ-δ)=Icc l t:=by congr 1 <;> ring
    rw [hE] at hLip
    obtain ⟨G,hG,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
    exact localized_clamped_trial_lip (K n) (hβ n) hlt.le (hW n) (fun x hx=>hS' n x (hIS hx)) hLip.1 hLip.2 hLg hG hGb
  choose M hM using hSl
  have hGM (n:ℕ):=localized_global_trial_mass (K n) (hβ n) (U n) (hMass n)
  have hGP (n:ℕ):=localized_global_trial_axial (K n) (hβ n) (hg.of_le (by simp)) hSupp (hM n) (U n) (hMass n) (hD' n)
  obtain ⟨V,W,hV,hW',hVT,hWT⟩:=localized_trial_strong K β hβ J hJ a b k (Ioo_subset_Icc_self.trans hI) hg hgc hSupp hS hR hF hK hDL
    (fun n x hx=>hS' n x (hIS hx)) hW (C:=1/δ) (by positivity) hDer U hGM hGP
  refine ⟨v,V,W,hV,hW',hVT,hWT,?_,?_,?_⟩
  · intro n;exact ⟨(hL n).continuous,hm n,ht n,hp n⟩
  · intro n
    filter_upwards [hDer n] with x hx hX
    have H:=hx hX
    exact ⟨H.1,H.2.1,by rw [localized_graph_slope_eq (K n) (hβ n) 0 x H.2.1];exact H.2.2.2,by rw [localized_graph_slope_eq (K n) (hβ n) 1 x H.1];exact H.2.2.1⟩
  · intro i
    filter_upwards [hDA'] with x hx hX
    have H:=hx hX
    exact localized_surplus_slope_limit K β hβ i x a (Eventually.of_forall fun n=>⟨(H.1 n).2,(H.1 n).1⟩) H.2.2 H.2.1
#print axioms localized_trial_seq
end RobinFull
