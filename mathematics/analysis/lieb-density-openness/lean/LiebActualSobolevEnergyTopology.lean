import LiebActualWeakJetUniqueness

/-! The genuine usual Sobolev norm squared (wave mass plus every
Cartesian derivative's kinetic energy) defines the very same strong
topology as the finite product graph used by the manuscript theorem.
This includes arbitrary filters, not just sequence convergence. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d H

def actualSobolevEnergy (z:Z):ℝ:=‖z.1‖^2+∑ i:I,‖z.2 i‖^2

theorem actual_sobolev_energy_bounds (z:Z) :
    ‖z‖^2≤actualSobolevEnergy z ∧
    actualSobolevEnergy z≤(1+(Fintype.card I:ℝ))*‖z‖^2 := by
  let Q:=actualSobolevEnergy z
  have hQ:0≤Q:=add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hMass:‖z.1‖^2≤Q:=le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hJet i:‖z.2 i‖^2≤Q:=by
    have h:‖z.2 i‖^2≤∑ j:I,‖z.2 j‖^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg ‖z.2 j‖) (Finset.mem_univ i)
    exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  have h1:‖z.1‖≤Real.sqrt Q:=by
    have h:=Real.sq_sqrt hQ
    nlinarith [norm_nonneg z.1,Real.sqrt_nonneg Q]
  have h2:‖z.2‖≤Real.sqrt Q:=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have h:=Real.sq_sqrt hQ
    nlinarith [hJet i,norm_nonneg (z.2 i),Real.sqrt_nonneg Q]
  have hz:‖z‖≤Real.sqrt Q:=by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨h1,h2⟩
  have hL:‖z‖^2≤Q:=by nlinarith [Real.sq_sqrt hQ,Real.sqrt_nonneg Q,norm_nonneg z]
  have hU1:‖z.1‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _) (by rw [Prod.norm_def];exact le_max_left _ _) 2
  have hU2 i:‖z.2 i‖^2≤‖z‖^2:=pow_le_pow_left₀ (norm_nonneg _)
    ((norm_le_pi_norm z.2 i).trans (by rw [Prod.norm_def];exact le_max_right _ _)) 2
  have hSum:∑ i:I,‖z.2 i‖^2≤∑ _i:I,‖z‖^2:=Finset.sum_le_sum fun i _=>hU2 i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
  refine ⟨hL,?_⟩
  unfold actualSobolevEnergy
  nlinarith only [hU1,hSum]

theorem actual_H1_strong_iff_sobolev_energy {A:Type*} (l:Filter A) (f:A→Z) (z:Z) :
    Tendsto f l (𝓝 z) ↔ Tendsto (fun a=>actualSobolevEnergy (f a-z)) l (𝓝 0) := by
  have hC:0≤1+(Fintype.card I:ℝ):=by positivity
  have hE a:=actual_sobolev_energy_bounds (f a-z)
  constructor
  · intro h
    have hN:Tendsto (fun a=>‖f a-z‖^2) l (𝓝 0):=by
      simpa using (h.sub (tendsto_const_nhds (x:=z))).norm.pow 2
    have hU:Tendsto (fun a=>(1+(Fintype.card I:ℝ))*‖f a-z‖^2) l (𝓝 0):=by
      simpa using hN.const_mul (1+(Fintype.card I:ℝ))
    exact squeeze_zero (fun a=>(sq_nonneg ‖f a-z‖).trans (hE a).1) (fun a=>(hE a).2) hU
  · intro h
    have hN:Tendsto (fun a=>‖f a-z‖^2) l (𝓝 0):=
      squeeze_zero (fun a=>sq_nonneg _) (fun a=>(hE a).1) h
    have hV:Tendsto (fun a=>‖f a-z‖) l (𝓝 0):=by
      have hs:=(Real.continuous_sqrt.tendsto 0).comp hN
      simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hV

#print axioms actual_sobolev_energy_bounds
#print axioms actual_H1_strong_iff_sobolev_energy
end LiebFiniteSpinSewing
