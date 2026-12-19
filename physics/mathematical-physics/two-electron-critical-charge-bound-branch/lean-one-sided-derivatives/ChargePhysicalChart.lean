import ChargeContourIntertwine
import ChargeProjectedError
import Mathlib.Analysis.Analytic.Constructions
open Filter Set Metric MeasureTheory Topology
namespace CriticalChargeJets
variable {X H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- Actual sandwiched form-resolvent data at one positive epsilon. The
standard spectral/Riesz input appears as the pointwise common-domain
resolvent identity, contour idempotence and moment identities, and local
isolated real branch inclusion. No eigenvalue approximation is assumed. -/
structure ChargeSpectralFrame
    (J A W : X→ₗ[ℂ] H) (u₀ : X) (E : ℝ→ℝ)
    (ε a η M L₀ D₀ : ℝ) where
  L : H→L[ℂ] H
  D : H→L[ℂ] H
  B : ℂ→(H→L[ℂ] H)
  φ : H
  ℓ : H→L[ℂ] ℂ
  boundL : ‖L‖≤L₀
  boundD : ‖D‖≤D₀
  boundB : ∀ w∈sphere ((E ε):ℂ) (a*ε),‖B w‖≤M/ε
  baseIntegrable : CircleIntegrable (fun w => L*B w*L) ((E ε):ℂ) (a*ε)
  baseRank : ∀ y, contourMoment (fun w => L*B w*L) ((E ε):ℂ) (a*ε) 0 y=ℓ y • φ
  baseNorm : ‖contourMoment (fun w => L*B w*L) ((E ε):ℂ) (a*ε) 0‖≤1
  baseCoordinate : ℓ φ=1
  baseOverlap : (1:ℝ)/2 ≤ ‖contourMoment (fun w => L*B w*L) ((E ε):ℂ) (a*ε) 0 (J u₀)‖
  analyticMoments : ∀ j≤1, AnalyticOnNhd ℂ
    (fun z => contourMoment (fun w => sandwichedResolvent L (B w) D (z-(ε:ℂ)))
      ((E ε):ℂ) (a*ε) j) (closedBall (ε:ℂ) (η*ε))
  integrableMoments : ∀ z∈closedBall (ε:ℂ) (η*ε), ∀ j≤1,
    CircleIntegrable (fun w => w^j • sandwichedResolvent L (B w) D (z-(ε:ℂ)))
      ((E ε):ℂ) (a*ε)
  rieszAlgebra : ∀ z∈closedBall (ε:ℂ) (η*ε),
    let F := fun w => sandwichedResolvent L (B w) D (z-(ε:ℂ))
    let P := contourMoment F ((E ε):ℂ) (a*ε) 0
    let T := contourMoment F ((E ε):ℂ) (a*ε) 1
    (∀ y,P (P y)=P y) ∧ (∀ y,P (T y)=T y) ∧ (∀ y,T (P y)=T y)
  resolventIdentity : ∀ z∈closedBall (ε:ℂ) (η*ε), ∀ w∈sphere ((E ε):ℂ) (a*ε),
    ∀ v, sandwichedResolvent L (B w) D (z-(ε:ℂ)) (A v+z • W v) =
      w • sandwichedResolvent L (B w) D (z-(ε:ℂ)) (J v)-J v
  actualRealMode : ∀ᶠ x : ℝ in 𝓝 ε, ∃ y : H, y≠0 ∧
    let F := fun w => sandwichedResolvent L (B w) D ((x:ℂ)-(ε:ℂ))
    let P := contourMoment F ((E ε):ℂ) (a*ε) 0
    let T := contourMoment F ((E ε):ℂ) (a*ε) 1
    P y=y ∧ T y=(E x : ℂ) • y

namespace ChargeSpectralFrame

noncomputable def base {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀) : H→L[ℂ] H :=
  contourMoment (fun w => S.L*S.B w*S.L) ((E ε):ℂ) (a*ε) 0

noncomputable def family {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀) (z w : ℂ) : H→L[ℂ] H :=
  sandwichedResolvent S.L (S.B w) S.D (z-(ε:ℂ))

noncomputable def moment {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀) (j : ℕ) (z : ℂ) : H→L[ℂ] H :=
  contourMoment (S.family z) ((E ε):ℂ) (a*ε) j

noncomputable def value {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀) (z : ℂ) :=
  S.ℓ (S.moment 1 z S.φ) / S.ℓ (S.moment 0 z S.φ)

theorem close_to_real {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    {z : ℂ} (hz : z∈closedBall (ε:ℂ) (η*ε)) (hε : 0<ε) (ha : 0≤a)
    (hM : 0≤M) (hL : 0≤L₀) (hD : 0≤D₀) (hsmall : η*D₀*M≤1/2) :
    ‖S.moment 0 z-S.base‖ ≤ 2*a*L₀^2*D₀*M^2*η := by
  have hd : ‖z-(ε:ℂ)‖≤η*ε := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
  have hs : ‖z-(ε:ℂ)‖*‖S.D‖*(M/ε)≤1/2 := by
    calc
      _ ≤ (η*ε)*D₀*(M/ε) := mul_le_mul_of_nonneg_right (mul_le_mul hd S.boundD (norm_nonneg _) ((norm_nonneg _).trans hd)) (div_nonneg hM hε.le)
      _ = η*D₀*M := by field_simp
      _ ≤ _ := hsmall
  have hInt : CircleIntegrable (S.family z) ((E ε):ℂ) (a*ε) := by
    simpa [family] using S.integrableMoments z hz 0 (by norm_num)
  have hb := projection_difference_from_sandwich S.L S.D S.B ((E ε):ℂ)
    (z-(ε:ℂ)) hε ha hM S.boundB hs hInt S.baseIntegrable
  refine hb.trans ?_
  have hd' := (div_le_iff₀ hε).2 hd
  gcongr
  · exact S.boundL
  · exact S.boundD

theorem moment_identity {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    {z : ℂ} (hz : z∈closedBall (ε:ℂ) (η*ε)) (hR : 0≤a*ε) (v : X) :
    S.moment 0 z (A v+z • W v)=S.moment 1 z (J v) := by
  exact contour_intertwines_pencil J A W (S.family z) ((E ε):ℂ) z hR
    (by simpa [family] using S.integrableMoments z hz 0 (by norm_num))
    (by simpa [family] using S.integrableMoments z hz 1 le_rfl)
    (S.resolventIdentity z hz) v

theorem rank_value {J A W : X→ₗ[ℂ] H} {u₀ E ε a η M L₀ D₀}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    {z : ℂ} (hz : z∈closedBall (ε:ℂ) (η*ε)) (hnear : ‖S.moment 0 z-S.base‖<1) :
    S.ℓ (S.moment 0 z S.φ)≠0 ∧
      ∀ y,S.moment 1 z y = S.value z • S.moment 0 z y :=
  compressed_moment_rank_one S.base (S.moment 0 z) (S.moment 1 z) S.ℓ S.φ
     S.baseRank (S.rieszAlgebra z hz).1 hnear S.baseCoordinate
      (S.rieszAlgebra z hz).2.1 (S.rieszAlgebra z hz).2.2

end ChargeSpectralFrame
end CriticalChargeJets
