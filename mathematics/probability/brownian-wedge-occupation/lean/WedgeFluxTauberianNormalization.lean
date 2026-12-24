import WedgeBoundaryFluxIntegral
open Real Set MeasureTheory intervalIntegral Filter
noncomputable section
namespace BrownianWedgeOccupation

/-- Time-truncated physical boundary flux converges to its full finite
positive integral by monotone set-integral convergence. -/
theorem boundary_flux_converges (P : ℝ → ℝ) (hi : IntegrableOn P (Ioi 0) volume) :
    Tendsto (fun t : ℝ => ∫ s in (0:ℝ)..t, P s) atTop
      (nhds (∫ s in Ioi (0:ℝ), P s)) := by
  have hset : (⋃ t:ℝ, Ioc (0:ℝ) t)=Ioi 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨t,ht⟩
      exact ht.1
    · intro hx
      exact ⟨x,⟨hx,le_rfl⟩⟩
  have hm : Monotone (fun t : ℝ => Ioc (0:ℝ) t) := fun _ _ h x hx => ⟨hx.1,hx.2.trans h⟩
  have h := tendsto_setIntegral_of_monotone (fun t : ℝ => measurableSet_Ioc (a:=(0:ℝ)) (b:=t)) hm
    (show IntegrableOn P (⋃ t:ℝ, Ioc (0:ℝ) t) volume by rw [hset]; exact hi)
  rw [hset] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (intervalIntegral.integral_of_le ht).symm

/-- The actual positive-measure Tauberian limiting density has the
Laplace transform Γ(p) λ^{-p} before normalization. -/
theorem laplace_power_density (p lam : ℝ) (hp : 0<p) (hl : 0<lam) :
    (∫ s in Ioi (0:ℝ), Real.exp (-lam*s)*s^(p-1)) =
      Real.Gamma p*lam^(-p) := by
  let f := fun x : ℝ => Real.exp (-x)*x^(p-1)
  have h := integral_comp_mul_left_Ioi f 0 hl
  rw [mul_zero,smul_eq_mul,← Real.Gamma_eq_integral hp] at h
  have he : (∫ s in Ioi (0:ℝ), f (lam*s)) =
      lam^(p-1)*(∫ s in Ioi (0:ℝ), Real.exp (-lam*s)*s^(p-1)) := by
    rw [← MeasureTheory.integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [f]
    rw [Real.mul_rpow hl.le (le_of_lt hx),show -(lam*x)= -lam*x by ring]
    ring
  rw [he] at h
  have hpow : lam^(p-1)*lam^(-p)=lam⁻¹ := by
    rw [← Real.rpow_add hl,show p-1+(-p)=(-1:ℝ) by ring,Real.rpow_neg hl.le,Real.rpow_one]
  apply (mul_left_cancel₀ (Real.rpow_pos_of_pos hl (p-1)).ne')
  rw [h]
  rw [show lam^(p-1)*(Real.Gamma p*lam^(-p))=Real.Gamma p*(lam^(p-1)*lam^(-p)) by ring,hpow]
  ring

/-- The cumulative measure of the limiting Tauberian density, with its
actual normalization, is a^p/Γ(1+p). -/
theorem tauberian_cumulative_density (p a : ℝ) (hp : 0<p) (ha : 0≤a) :
    (∫ s in (0:ℝ)..a, (Real.Gamma p)⁻¹*s^(p-1)) =
      a^p/Real.Gamma (1+p) := by
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show -1<p-1 by linarith)),
    show p-1+1=p by ring,Real.zero_rpow hp.ne',sub_zero,
    add_comm (1:ℝ) p,Real.Gamma_add_one hp.ne']
  field_simp [(Real.Gamma_pos_of_pos hp).ne',hp.ne']

def kappa (α : ℝ) :=
    (4/Real.pi)*2^(-α/2)*Real.Gamma (1+α/2)/Real.Gamma (1+α)
def coefficient (α L : ℝ) :=
    (4/Real.pi)*2^(-α/2)*L/Real.Gamma (1+α)

/-- Exact normalization of the paper's tail constant after the positive
Laplace-Tauberian argument. -/
theorem exact_tail_coefficient (α L : ℝ) (hα : 0<α) :
    kappa α*L/Real.Gamma (1+α/2)=coefficient α L := by
  unfold kappa coefficient
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0<1+α/2)).ne']

theorem positive_tail_coefficient (α L : ℝ) (hα : 0<α) (hL : 0<L) :
    0<coefficient α L := by
  unfold coefficient
  have hp : 0<Real.pi := Real.pi_pos
  have hg := Real.Gamma_pos_of_pos (by linarith : 0<1+α)
  positivity

/-- The normalization ratio of the two path-weighted occupation measures
has the stated product distribution limit once their finite-measure
convergence has been obtained. No path tightness is presumed proved. -/
theorem actual_allowance_fraction_limit (α L a M : ℝ) (hα : 0<α) (hL : 0<L)
    (num den : ℝ→ℝ)
    (hn : Tendsto num (nhdsWithin (0:ℝ) (Ioi 0))
      (nhds (coefficient α L*a^(α/2)*M)))
    (hd : Tendsto den (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (coefficient α L))) :
    Tendsto (fun e => num e/den e) (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (a^(α/2)*M)) := by
  have hpos := positive_tail_coefficient α L hα hL
  convert hn.div hd hpos.ne' using 1
  congr 1
  field_simp [hpos.ne']

#print axioms boundary_flux_converges
#print axioms laplace_power_density
#print axioms tauberian_cumulative_density
#print axioms exact_tail_coefficient
#print axioms positive_tail_coefficient
#print axioms actual_allowance_fraction_limit
end BrownianWedgeOccupation

