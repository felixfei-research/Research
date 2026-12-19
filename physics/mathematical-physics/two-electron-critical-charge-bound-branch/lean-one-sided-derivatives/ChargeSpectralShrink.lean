import ChargePhysicalEndpoint
open Set Filter Topology Metric Finset
open scoped ContDiff
namespace CriticalChargeJets
variable {X H : Type*} [AddCommGroup X] [Module ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]


namespace ChargeSpectralFrame
noncomputable def shrink {J A W : X→ₗ[ℂ] H} {u₀ : X} {E : ℝ→ℝ}
    {ε a η M L₀ D₀ η' : ℝ}
    (S : ChargeSpectralFrame J A W u₀ E ε a η M L₀ D₀)
    (hε : 0≤ε) (hη : η'≤η) : ChargeSpectralFrame J A W u₀ E ε a η' M L₀ D₀ :=
  let hsub := closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hη hε)
    (x := (ε:ℂ))
  { L := S.L
    D := S.D
    B := S.B
    φ := S.φ
    ℓ := S.ℓ
    boundL := S.boundL
    boundD := S.boundD
    boundB := S.boundB
    baseIntegrable := S.baseIntegrable
    baseRank := S.baseRank
    baseNorm := S.baseNorm
    baseCoordinate := S.baseCoordinate
    baseOverlap := S.baseOverlap
    analyticMoments := fun j hj => (S.analyticMoments j hj).mono hsub
    integrableMoments := fun z hz => S.integrableMoments z (hsub hz)
    rieszAlgebra := fun z hz => S.rieszAlgebra z (hsub hz)
    resolventIdentity := fun z hz => S.resolventIdentity z (hsub hz)
    actualRealMode := S.actualRealMode }
end ChargeSpectralFrame

theorem charge_contour_shrinking_radius {a η M L₀ D₀ : ℝ}
    (ha : 0≤a) (hη : 0<η) (hM : 0≤M) (hD₀ : 0≤D₀) :
    ∃ η' : ℝ, 0<η' ∧ η'≤η ∧ η'*D₀*M≤1/2 ∧ 2*a*L₀^2*D₀*M^2*η'≤1/8 := by
  let Q := D₀*M
  let K := 2*a*L₀^2*D₀*M^2
  let b := 1/(2*(Q+1))
  let c := 1/(8*(K+1))
  let t := min η (min b c)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hc : 0<c := by dsimp [c]; positivity
  have ht0 : 0<t := lt_min hη (lt_min hb hc)
  have htb : t≤b := (min_le_right η (min b c)).trans (min_le_left _ _)
  have htc : t≤c := (min_le_right η (min b c)).trans (min_le_right _ _)
  refine ⟨t,ht0,min_le_left _ _,?_,?_⟩
  · change t*D₀*M≤_
    have hh := mul_le_mul_of_nonneg_right htb hQ
    have he : b*Q≤1/2 := by
      dsimp [b]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    exact (show t*D₀*M≤b*Q by dsimp [Q] at hh ⊢; linarith only [hh]).trans he
  · change K*t≤_
    have hh := mul_le_mul_of_nonneg_left htc hK
    have he : K*c≤1/8 := by
      dsimp [c]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    exact hh.trans he

theorem physical_coulomb_endpoint_derivatives (J onebody repulsion : X→ₗ[ℂ] H)
    (g₀ : ℝ) (energy : ℝ→ℝ) (u : ℕ→X) (e : ℕ→ℝ)
    {a η M L₀ D₀ r : ℝ} (ha : 0<a) (hη : 0<η) (hM : 0≤M) (hL₀ : 0≤L₀)
    (hD₀ : 0≤D₀) (hr : 0<r)
    (hS : ∀ ε∈Ioo 0 r, ChargeSpectralFrame J (cqThresholdPencil J onebody repulsion g₀)
      (-repulsion) (u 0) (fun ε=>energy (g₀-ε)+1/2) ε a η M L₀ D₀)
    (hE : energy g₀ = -(1/2:ℝ)) (hU : ‖J (u 0)‖≤1)
    (hA : cqThresholdPencil J onebody repulsion g₀ (u 0)=0)
    (hrec : ∀ j,cqThresholdPencil J onebody repulsion g₀ (u (j+1)) - repulsion (u j)=
       ∑ k∈range (j+1),(e (k+1):ℂ) • J (u (j-k))) :
    ContDiffOn ℝ ∞ (fun ε=>energy (g₀-ε)+1/2) (Ico 0 r) ∧
      ∀ k, iteratedDerivWithin k (fun ε=>energy (g₀-ε)+1/2) (Ico 0 r) 0 =
        (if k=0 then 0 else (k.factorial:ℝ)*e k) := by
  obtain ⟨η',hp,hle,hsmall,hproj⟩ :=
    charge_contour_shrinking_radius (L₀ := L₀) ha.le hη hM hD₀
  exact physical_coulomb_one_sided_jets J onebody repulsion g₀ energy u e ha hp hM hL₀ hD₀ hr
    hsmall hproj (fun ε h => (hS ε h).shrink h.1.le hle) hE hU hA hrec

end CriticalChargeJets
