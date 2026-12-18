import MuellerTrial
open Set MeasureTheory Filter
open scoped Topology
namespace MuellerPair

noncomputable def annularPair {d : ℕ} (ε : ℝ) (g h : Euc d→ℝ) (z : Euc d×Euc d) : ℝ :=
  g z.1 * normalizedDilation ε h z.2

noncomputable def kineticForm {d : ℕ} (F : Euc d×Euc d→ℝ) : ℝ :=
  (1/2)*(∫ z, ‖fderiv ℝ (fun u => F (u,z.2)) z.1‖^2+
    ‖fderiv ℝ (fun u => F (z.1,u)) z.2‖^2 ∂ (volume.prod volume))

noncomputable def pairPotential (p κ : ℝ) {d : ℕ} (r : Euc d) :=
  (κ^2 / (2:ℝ)^(p/2))*‖r‖^(-p)

noncomputable def truncatedPairPotential (p κ N : ℝ) {d : ℕ} (r : Euc d) :=
  if r=0 then N else min N (pairPotential p κ r)

noncomputable def normalizedRelativeKinetic {d : ℕ} (h : Euc d→ℝ) :=
  ∫ r, ‖fderiv ℝ h r‖^2

theorem pair_sq_norm {d : ℕ} (g h : Euc d→ℝ) {ε : ℝ} (hε : 0<ε)
    (hg : (∫ z,g z^2)=1) (hh : (∫ r,h r^2)=1) :
    (∫ z,annularPair ε g h z^2 ∂ (volume.prod volume))=1 := by
  simp only [annularPair,mul_pow]
  rw [integral_prod_mul (fun z => g z^2) (fun r => normalizedDilation ε h r^2),
    hg,raw_dilation_sq h hε,hh,one_mul]

theorem relative_actual_potential {d : ℕ} (g h : Euc d→ℝ) {ε p κ N a : ℝ}
    (hε : 0<ε) (ha : 0<a) (hp : 0≤p)
    (hN : pairPotential p κ (d:=d) (0:Euc d)≤N)
    (hBound : κ^2/(2:ℝ)^(p/2)*(ε*a)^(-p)≤N)
    (hSupport : ∀ r, h r≠0 → a≤‖r‖) (hg : (∫ z,g z^2)=1) :
    (∫ z,truncatedPairPotential p κ N z.2*annularPair ε g h z^2 ∂ (volume.prod volume)) =
      κ^2/(2:ℝ)^(p/2)*ε^(-p)*(∫ r,‖r‖^(-p)*h r^2) := by
  have hE (r : Euc d) : truncatedPairPotential p κ N r * normalizedDilation ε h r^2 =
      (κ^2/(2:ℝ)^(p/2)) * (‖r‖^(-p)*normalizedDilation ε h r^2) := by
    by_cases hz : h (ε⁻¹ • r)=0
    · simp [normalizedDilation,hz]
    · have hR : ε*a≤‖r‖ := by
        have hh := hSupport _ hz
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),inv_mul_eq_div] at hh
        exact (le_div_iff₀ hε).mp hh |>.trans' (by ring_nf; exact le_rfl)
      have hr : r≠0 := by
        intro hr
        rw [hr,norm_zero] at hR
        exact (not_le_of_gt (mul_pos hε ha)) hR
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hε ha) hR
        (neg_nonpos.mpr hp)) (by positivity : 0≤κ^2/(2:ℝ)^(p/2))
      have hT : pairPotential p κ r≤N := hle.trans hBound
      rw [truncatedPairPotential,if_neg hr,min_eq_right hT,pairPotential,mul_assoc]
  have hQ (z : Euc d×Euc d) : truncatedPairPotential p κ N z.2*annularPair ε g h z^2 =
      g z.1^2*(truncatedPairPotential p κ N z.2*normalizedDilation ε h z.2^2) := by
    rw [annularPair,mul_pow]; ring
  simp_rw [hQ,hE]
  rw [integral_prod_mul (fun z => g z^2) (fun r => κ^2/(2:ℝ)^(p/2)*(‖r‖^(-p)*
    normalizedDilation ε h r^2)),hg,one_mul,integral_const_mul,raw_dilation_coulomb_potential h hε]
  ring

theorem actual_pair_kinetic {d : ℕ} (g h : Euc d→ℝ) {ε : ℝ} (hε : 0<ε)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hgn : (∫ z,g z^2)=1) (hhn : (∫ r,h r^2)=1)
    (hg0 : Integrable (fun z => g z^2) volume) (hh0 : Integrable (fun r => normalizedDilation ε h r^2) volume)
    (hg1 : Integrable (fun z => ‖fderiv ℝ g z‖^2) volume)
    (hh1 : Integrable (fun r => ‖fderiv ℝ (normalizedDilation ε h) r‖^2) volume) :
    kineticForm (annularPair ε g h)=
      (1/2)*(normalizedRelativeKinetic g+ε⁻¹^2*normalizedRelativeKinetic h) := by
  have dH : Differentiable ℝ (normalizedDilation ε h) := by
    unfold normalizedDilation
    fun_prop
  have cz (z r : Euc d) :
      ‖fderiv ℝ (fun u => annularPair ε g h (u,r)) z‖^2=
        ‖fderiv ℝ g z‖^2*(normalizedDilation ε h r)^2 := by
    have hd := (hg z).hasFDerivAt.fun_const_smul (R:=ℝ) (normalizedDilation ε h r)
    have he : (fun u => annularPair ε g h (u,r)) =
      (fun u => (normalizedDilation ε h r) • g u) := by funext; simp [annularPair,mul_comm]
    rw [he,hd.fderiv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
  have cr (z r : Euc d) :
      ‖fderiv ℝ (fun u => annularPair ε g h (z,u)) r‖^2=
        (g z)^2*‖fderiv ℝ (normalizedDilation ε h) r‖^2 := by
    have hd := (dH r).hasFDerivAt.fun_const_smul (R:=ℝ) (g z)
    change ‖fderiv ℝ (fun u => (g z) • normalizedDilation ε h u) r‖^2=_
    rw [hd.fderiv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold kineticForm normalizedRelativeKinetic
  simp_rw [cz,cr]
  rw [integral_add (hg1.mul_prod hh0) (hg0.mul_prod hh1),
    integral_prod_mul (fun z => ‖fderiv ℝ g z‖^2) (fun r => normalizedDilation ε h r^2),
    integral_prod_mul (fun z => g z^2) (fun r => ‖fderiv ℝ (normalizedDilation ε h) r‖^2),
    raw_dilation_sq h hε,raw_dilation_kinetic hh hε,hgn,hhn,mul_one,one_mul]

end MuellerPair
