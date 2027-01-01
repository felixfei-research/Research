import RobinColumnMassProportion
import RobinBoundedThinPairReadout
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2500000
theorem bounded_thin_no_gap_zero (D : ℕ→DiameterAlignedBody) (β : ℕ→ℝ)
    (hβ : ∀ n,0≤β n) {M : ℝ} (hM : 0≤M)
    (hRatio : ∀ n,β n/alignedThickness (D n)≤M)
    (hThin : Tendsto (fun n=>alignedThickness (D n)) atTop (𝓝 0))
    (hGap : Tendsto (fun n=>robinEigenvalue (alignedRobinCentered (D n)) (β n) 1-
      robinEigenvalue (alignedRobinCentered (D n)) (β n) 0) atTop (𝓝 0)) : False := by
  let R (n:ℕ):=β n/alignedThickness (D n)
  let E (n:ℕ) (i:Fin 2):=robinEigenvalue (alignedRobinCentered (D n)) (β n) i.val
  have hR : ∀ n,R n∈Icc (0:ℝ) M:=fun n=>⟨div_nonneg (hβ n) (aligned_thickness_spec (D n)).2.1.le,hRatio n⟩
  have hE (n:ℕ) (i:Fin 2) : E n i≤boundedTrialUpper M := by
    have H:=bounded_trial_actual_second_upper (D n) (hβ n) hM (hRatio n)
    fin_cases i
    · exact (robin_first_le_second (alignedRobinCentered (D n)) (hβ n)).trans H
    · exact H
  have hE0 : ∀ n,E n 0∈Icc (0:ℝ) (boundedTrialUpper M):=fun n=>⟨robin_eigenvalue_nonnegative _ (hβ n) _,hE n 0⟩
  obtain ⟨b,hb,α,hα,hRlim⟩:=isCompact_Icc.tendsto_subseq' (Frequently.of_forall hR)
  obtain ⟨e,he,γ,hγ,hElim⟩:=isCompact_Icc.tendsto_subseq' (Frequently.of_forall (fun n=>hE0 (α n)))
  let θ:=α∘γ
  have hθ:=hα.comp hγ
  have hR' := hRlim.comp hγ.tendsto_atTop
  have hE1 : Tendsto (fun n=>E (θ n) 1) atTop (𝓝 e) := by
    have H:=(hGap.comp hθ.tendsto_atTop).add hElim
    convert H using 1
    · funext n
      change E (θ n) 1 = (E (θ n) 1-E (θ n) 0)+E (θ n) 0
      ring
    · simp
  have hEL (i:Fin 2):Tendsto (fun n=>E (θ n) i) atTop (𝓝 e):=by fin_cases i;exact hElim;exact hE1
  let D₀:=D∘θ
  let β₀:=β∘θ
  obtain ⟨u,K,c,φ,w,v,hφ,hO,hN,hu,hZ,hW,hKA,hball,hB,hHaus,hRest,hWeak,hStrong⟩:=
    bounded_thin_pair_readout D₀ β₀ (fun n=>hβ (θ n)) hM (fun n=>hRatio (θ n)) (hThin.comp hθ.tendsto_atTop)
  let D₁:=D₀∘φ
  let β₁:=β₀∘φ
  let ψ:=θ∘φ
  have hψ:=hθ.comp hφ
  have hD : ∀ n,(boundedThinRegion (D₁ n)).carrier⊆planarAmbientTwo.carrier:=fun n=>bounded_thin_region_ambient _
  have hm (n:ℕ) (i:Fin 2):‖H1Mass (alignedRobinRegion (D₁ n)) (u (φ n) i)‖=1:=(hO (φ n)).norm_eq_one i
  have hS (i:Fin 2) := hStrong i
  have hS' (i:Fin 2) : Tendsto (fun n=>ambientEmbed (boundedThinRegion (D₁ n)) planarAmbientTwo
       (H1Mass (boundedThinRegion (D₁ n)) (boundedThinLift (D₁ n) (u (φ n) i)))) atTop
       (𝓝 (ambientEmbed K planarAmbientTwo (H1Mass K (w i)))) := by
    simpa only [D₁,Function.comp_apply,ambient_graph_mass] using hS i
  have hP (i:Fin 2) : H1Mass K (w i)=ᵐ[BulkMeasure K.carrier] fun z=>columnProfile K (w i) (euclideanX z):=
    bounded_limit_profile_ae D₁ K hHaus (w i) (hZ i)
  have hMom (i:Fin 2) : IntervalWeakDerivative (Ioo (0:ℝ) 1) (columnMomentum K (w i))
        (fun x=>(2*b-e*columnHeight K x)*columnProfile K (w i) x) := by
    apply column_axial_weak_momentum D₁ K hHaus (w i) (hP i) b e
    intro g hg hgc a ha hs
    exact bounded_thin_limit_axial_equation D₁ K planarAmbientTwo hD hKA hHaus β₁ (fun n=>E (ψ n) i)
      hM (fun n=>hβ (ψ n)) (fun n=>hRatio (ψ n)) (hR'.comp hφ.tendsto_atTop)
      (hThin.comp hψ.tendsto_atTop) (fun n=>hE (ψ n) i) ((hEL i).comp hφ.tendsto_atTop)
      (fun n=>u (φ n) i) (fun n=>hu (φ n) i) (fun n=>hm n i) (w i) (v i) (hRest i)
      (Real.sqrt_nonneg _) (fun n=>hN (φ n) i) (hWeak i) (hS' i) hg hgc ha hs
  have hFlux : ∀ g : ℝ→ℝ,ContDiff ℝ ∞ g→HasCompactSupport g→
      (∫ z,g (euclideanX z)*planarFluxField K (w 0) (w 1) z ∂BulkMeasure K.carrier)=0 := by
    intro g hg hc
    exact bounded_thin_limit_flux_zero D₁ K planarAmbientTwo hD hKA hHaus β₁ (fun n=>E (ψ n))
      (hGap.comp hψ.tendsto_atTop) (fun n=>u (φ n)) (fun n=>hu (φ n)) hm w v hRest
      (Real.sqrt_nonneg _) (fun n=>hN (φ n)) hWeak hS' hg hc
  have hn : H1Mass K (w 0)≠0:=by
    intro he
    have H:=hW.norm_eq_one 0
    change ‖H1Mass K (w 0)‖=1 at H
    rw [he,norm_zero] at H
    norm_num at H
  obtain ⟨k,hk⟩:=column_ode_mass_dependent D₁ K hHaus (w 0) (w 1) (hP 0) (hP 1)
    b e (hMom 0) (hMom 1) (column_wronskian_weak_zero K (w 0) (w 1) (hP 0) (hP 1) hFlux) hn
  have hI := orthonormal_iff_ite.mp hW (0:Fin 2) (1:Fin 2)
  change ⟪H1Mass K (w 0),H1Mass K (w 1)⟫_ℝ=0 at hI
  rw [hk,real_inner_smul_right,real_inner_self_eq_norm_sq,show ‖H1Mass K (w 0)‖=1 from hW.norm_eq_one 0] at hI
  norm_num at hI
  have h1:=hW.norm_eq_one 1
  change ‖H1Mass K (w 1)‖=1 at h1
  rw [hk,hI,zero_smul,norm_zero] at h1
  norm_num at h1
#print axioms bounded_thin_no_gap_zero
end RobinFull
