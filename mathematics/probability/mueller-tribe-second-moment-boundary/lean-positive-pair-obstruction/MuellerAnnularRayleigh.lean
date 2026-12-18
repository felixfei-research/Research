import MuellerPairTrial
import AnnularDominance
open Set MeasureTheory Filter
open scoped Topology
namespace MuellerPair

noncomputable def physicalAnnularTruncation (p κ a ε : ℝ) :=
  1 + κ^2/(2:ℝ)^(p/2)*(ε*a)^(-p)

noncomputable def annularPotentialForm {d : ℕ} (p κ N : ℝ) (F : Euc d×Euc d→ℝ) :=
  ∫ z,truncatedPairPotential p κ N z.2*F z^2 ∂(volume.prod volume)

theorem actual_annular_rayleigh_escape {d : ℕ} (g h : Euc d→ℝ) {p κ a : ℝ}
    (ha : 0<a) (hp0 : 0≤p)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgn : (∫ z,g z^2)=1) (hhn : (∫ r,h r^2)=1)
    (hg0 : Integrable (fun z => g z^2) volume)
    (hg1 : Integrable (fun z => ‖fderiv ℝ g z‖^2) volume)
    (hh0 : ∀ ε>0, Integrable (fun r => normalizedDilation ε h r^2) volume)
    (hh1 : ∀ ε>0, Integrable (fun r => ‖fderiv ℝ (normalizedDilation ε h) r‖^2) volume)
    (hSupport : ∀ r, h r≠0 → a≤‖r‖)
    (hV : 0 < κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2))
    (hp : 2<p ∨ (p=2 ∧ normalizedRelativeKinetic h/2 <
      κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2))) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ z,annularPair ε g h z^2 ∂(volume.prod volume))=1 ∧
      c * ε^(-2:ℝ) ≤ annularPotentialForm p κ (physicalAnnularTruncation p κ a ε)
        (annularPair ε g h)-kineticForm (annularPair ε g h) := by
  let V := κ^2/(2:ℝ)^(p/2)*(∫ r,‖r‖^(-p)*h r^2)
  have hC : 0≤normalizedRelativeKinetic g/2 := by
    apply div_nonneg _ (by norm_num)
    exact integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨c,hc,hEsc⟩ := AnnularDominance.eventual_factor hV hC hp
  refine ⟨c,hc,?_⟩
  filter_upwards [hEsc,show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin] with ε H hε
  refine ⟨pair_sq_norm g h hε hgn hhn,?_⟩
  have hN : pairPotential p κ (d:=d) (0:Euc d)≤physicalAnnularTruncation p κ a ε := by
    rcases hp with hp|⟨rfl,_⟩
    · simp only [pairPotential,norm_zero,Real.zero_rpow (by linarith : -p≠0),mul_zero]
      unfold physicalAnnularTruncation
      positivity
    · simp only [pairPotential,norm_zero,Real.zero_rpow (by norm_num : -(2:ℝ)≠0),mul_zero]
      unfold physicalAnnularTruncation
      positivity
  have hBound : κ^2/(2:ℝ)^(p/2)*(ε*a)^(-p)≤physicalAnnularTruncation p κ a ε := by
    unfold physicalAnnularTruncation; linarith
  rw [annularPotentialForm,relative_actual_potential g h hε ha hp0 hN hBound hSupport hgn,
    actual_pair_kinetic g h hε hg hh hgn hhn hg0 (hh0 ε hε) hg1 (hh1 ε hε),
    show (ε⁻¹)^2=ε^(-2:ℝ) by rw [Real.rpow_neg hε.le,Real.rpow_two,inv_pow]]
  exact H.trans_eq (by ring)

end MuellerPair
