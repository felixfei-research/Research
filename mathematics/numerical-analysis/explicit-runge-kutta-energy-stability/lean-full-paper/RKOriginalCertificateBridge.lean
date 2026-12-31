import RKCompleteUniformAutonomous
open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace Matrix ContDiff
namespace RKFullPaper
open RKUniform
noncomputable section

def CertificateExists {n} (A : Tableau n) (ρ : ℝ) : Prop :=
  (∀ i,0≤A.b i) ∧ ∃ γ : Edges A → ℝ, (∀ e,0≤γ e) ∧ (certificate A ρ γ).PosSemidef

theorem clock_certificate_eq {n} (A : Tableau n) (ρ : ℝ) :
    CertificateExists A ρ ↔ ((∀ i,0≤(clockTableau A).b i) ∧
      ∃ γ : RKClockHistory.Edges (clockTableau A) → ℝ, (∀ e,0≤γ e) ∧
      (RKClockHistory.certificate (clockTableau A) ρ γ).PosSemidef) := by
  rfl

theorem exact_reduced_certificate_original {n} (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0<ρ) :
    (ActualUniform A ρ ↔ CertificateExists A ρ) ∧
    (¬ CertificateExists A ρ →
      ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin n)) → EuclideanSpace ℝ (Option (Fin n)),
      ∃ u : EuclideanSpace ℝ (Option (Fin n)), ‖u‖=1 ∧ (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
      (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧ (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ ρ*‖x-y‖) ∧
      ‖u‖ < ‖step A 0 1 u (fun s x => f (s,x))‖) :=
  ⟨exact_uniform_criterion_for_reduced A hred ρ hρ,bounded_smooth_witness_no_certificate A hred ρ hρ⟩

theorem exact_original_certificate_all_tableaux {n} (A : Tableau n) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (m : ℕ) (_ : m≤n) (B : Tableau m), ReducedKeys B ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (t h : ℝ) (u : E) (f : ℝ→E→E), step B t h u f=step A t h u f) ∧
      (ActualUniform A ρ ↔ CertificateExists B ρ) ∧
      (¬ CertificateExists B ρ →
        ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin m)) → EuclideanSpace ℝ (Option (Fin m)),
        ∃ u : EuclideanSpace ℝ (Option (Fin m)), ‖u‖=1 ∧ (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧
        (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧ (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ ρ*‖x-y‖) ∧
        ‖u‖ < ‖step A 0 1 u (fun s x => f (s,x))‖) := by
  obtain ⟨m,hm,B,hB,hs,hiff⟩ := exact_uniform_criterion_all_tableaux A ρ hρ
  refine ⟨m,hm,B,hB,hs,hiff,fun hNo=>?_⟩
  obtain ⟨f,u,hu,hb,hc,hd,hL,hg⟩ := bounded_smooth_witness_no_certificate B hB ρ hρ hNo
  exact ⟨f,u,hu,hb,hc,hd,hL,by rw [←hs]; exact hg⟩

theorem compact_smooth_autonomous_failure_reduced {n} (A : Tableau n) (hr : RowSum A)
    (hred : ReducedKeys A) (ho : SmoothClassicalOrder A 2) (h L : ℝ) (hh : 0<h) (hL : 0<L)
    (hNo : ¬ CertificateExists A (h*L)) :
    let H := EuclideanSpace ℝ (Option (Fin n))
    ∃ f : RKClockHistory.ClockHilbert H → RKClockHistory.ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
      (∀ z w, ‖f z-f w‖≤L*‖z-w‖) ∧
      ∃ u, ‖u‖<‖step A 0 h u (fun _ z=>f z)‖ := by
  obtain ⟨hb,hb2⟩ := RKClockHistory.local_order_two_forces_clock_moments (clockTableau A) (smooth_order_two_scalar A ho)
  obtain ⟨f,hc,hcomp,_,hsem,hlip,hg⟩ := RKClockHistory.exact_bounded_smooth_autonomous_growth_of_failed_certificate
    (clockTableau A) hred hr hb hb2 h L hh hL (fun H=>hNo ((clock_certificate_eq A _).mpr H))
  exact ⟨f,hc,hcomp,hsem,hlip,_,by rw [←clock_step_eq]; exact hg⟩

end
end RKFullPaper
#print axioms RKFullPaper.exact_original_certificate_all_tableaux
#print axioms RKFullPaper.compact_smooth_autonomous_failure_reduced
