import RobinRankOneFiberLimit
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1900000
theorem localized_mode_pair_readout (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (u:∀ n,Fin 2→H1 (alignedRobinRegion (K n)))
    (V:Fin 2→Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:∀ i,Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n))
      (localizedLift (K n) (β n) (hβ n) (u n i))) atTop (𝓝 (V i)))
    (hRem:∀ i,Tendsto (fun n=>‖alignedRemainderLp (K n) (β n) (H1Mass (alignedRobinRegion (K n)) (u n i))‖^2) atTop (𝓝 0))
    (J:Set ℝ) (a b k:ℝ) (hk:0≤k) (hk':k≤Real.pi)
    (hI:∀ z∈limitStrip J a b,∀ᶠ n in atTop,z∈(localizedRegion (K n) (β n) (hβ n)).carrier)
    (hM:∀ z∈limitStrip J a b,Tendsto (fun n=>localizedMode (K n) (β n) (hβ n) z) atTop (𝓝 (stripMode a b k z))) :
    ∃ (φ:ℕ→ℕ) (A:Fin 2→ℝ→ℝ),StrictMono φ ∧
      ∀ i,∀ᵐ x ∂(volume:Measure ℝ),x∈J→
        Tendsto (fun n=>localizedCoeff (K (φ n)) (β (φ n)) (hβ (φ n)) (u (φ n) i) x) atTop (𝓝 (A i x)) ∧
        ∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→V i (planeCart x y)=A i x*stripMode a b k (planeCart x y) := by
  let U (n:ℕ) (i:Fin 2):=globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n i))
  let R (n:ℕ) (i:Fin 2):=localizedRemainder (K n) (β n) (hβ n) (u n i)
  have hR (i:Fin 2):Tendsto (fun n=>R n i) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h:=Real.continuous_sqrt.continuousAt.tendsto.comp (hRem i)
    simp only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at h
    exact h.congr (fun n=>by change Real.sqrt (‖alignedRemainderLp (K n) (β n) (H1Mass (alignedRobinRegion (K n)) (u n i))‖^2)=‖R n i‖; rw [←localized_remainder_norm_sq (K n) (hβ n) (u n i),Real.sqrt_sq (norm_nonneg _)])
  obtain ⟨ψ,hψ,hU⟩:=lp_joint_strong_ae_subseq volume U V hV
  obtain ⟨χ,hχ,hQ⟩:=lp_joint_strong_ae_subseq volume (fun n i=>R (ψ n) i) (fun _=>0) (fun i=>(hR i).comp hψ.tendsto_atTop)
  let φ:=ψ∘χ
  have hφ:StrictMono φ:=hψ.comp hχ
  have hUa (i:Fin 2):∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>U (φ n) i z) atTop (𝓝 (V i z)):=
    hU.mono fun z hz=>(hz i).comp hχ.tendsto_atTop
  have hRa (i:Fin 2):∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>R (φ n) i z) atTop (𝓝 0):=by
    filter_upwards [hQ,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=(volume:Measure (Point 2)))] with z hz h0
    simpa only [h0,Pi.zero_apply] using hz i
  have hE (i:Fin 2):∀ᵐ z ∂(volume:Measure (Point 2)),z∈limitStrip J a b→
      ∀ᶠ n in atTop,R (φ n) i z=U (φ n) i z-
        localizedCoeff (K (φ n)) (β (φ n)) (hβ (φ n)) (u (φ n) i) (euclideanX z)*localizedMode (K (φ n)) (β (φ n)) (hβ (φ n)) z := by
    have H:=ae_all_iff.mpr (fun n=>localized_remainder_ae (K (φ n)) (hβ (φ n)) (u (φ n) i))
    filter_upwards [H] with z hz hZ
    exact (hφ.tendsto_atTop.eventually (hI z hZ)).mono fun n hn=>hz n hn
  have H (i:Fin 2):∃ A:ℝ→ℝ,∀ᵐ x ∂(volume:Measure ℝ),x∈J→
        Tendsto (fun n=>localizedCoeff (K (φ n)) (β (φ n)) (hβ (φ n)) (u (φ n) i) x) atTop (𝓝 (A x)) ∧
        ∀ᵐ y ∂(volume:Measure ℝ),y∈Ioo (a*x+b) (a*x+b+1)→V i (planeCart x y)=A x*stripMode a b k (planeCart x y) :=
    ae_fiber_rank_one_limit J a b k hk hk' (fun n=>localizedCoeff (K (φ n)) (β (φ n)) (hβ (φ n)) (u (φ n) i))
      (fun n=>U (φ n) i) (fun n=>R (φ n) i) (fun n=>localizedMode (K (φ n)) (β (φ n)) (hβ (φ n))) (V i)
      (hUa i) (hRa i) (hE i) (fun z hz=>(hM z hz).comp hφ.tendsto_atTop)
  choose A hA using H
  exact ⟨φ,A,hφ,hA⟩
#print axioms localized_mode_pair_readout
end RobinFull
