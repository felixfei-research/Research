import LiebActualSobolevEnergyTopology

/-! The original complex Hilbert fibre retains its full complex
values; realification supplies the unchanged norm for Cartesian
weak derivatives. The numerical energy used to describe the
strong topology is the literal integral Sobolev energy. -/
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d K

theorem actual_complex_L2_norm_square_integral (v:Lp K 2 (volume:Measure X)) :
    ‖v‖^2=∫ x,‖v x‖^2 := by
  have h:=actual_toLp_squared_difference volume (fun x=>v x) (0: X→K)
    (Lp.memLp v) (MemLp.zero)
  simpa only [Lp.toLp_coeFn,MemLp.toLp_zero,Pi.zero_apply,sub_zero] using h

theorem actual_complex_sobolev_energy_integral (z:Z) :
    actualSobolevEnergy z=(∫ x,‖z.1 x‖^2)+∑ i:I,∫ x,‖z.2 i x‖^2 := by
  unfold actualSobolevEnergy
  rw [actual_complex_L2_norm_square_integral z.1]
  congr 1
  exact Finset.sum_congr rfl fun i _=>actual_complex_L2_norm_square_integral (z.2 i)

theorem actual_complex_whole_space_H1_iff_distributional (z:Z) :
    z∈actualH1ZeroSet (H:=K) (Set.univ:Set X) ↔
      ActualDistributionalConfigurationPair (fun x=>z.1 x) (fun i x=>z.2 i x) :=
  actual_whole_space_H1_iff_distributional z

theorem actual_complex_H1_dirichlet_distributional (Ω:Set X) (z:Z)
    (hz:z∈actualH1ZeroSet (H:=K) Ω) :
    ActualDistributionalConfigurationPair (fun x=>z.1 x) (fun i x=>z.2 i x) :=
  actual_smooth_completion_distributional Ω _ _ ((actual_H1_zero_iff_smooth_dirichlet_graph Ω z).mp hz)

theorem actual_complex_H1_wave_projection_injective (Ω:Set X) :
    Function.Injective (fun z: {z:Z // z∈actualH1ZeroSet (H:=K) Ω}=>z.1.1) :=
  actual_H1_wave_projection_injective Ω

#print axioms actual_complex_L2_norm_square_integral
#print axioms actual_complex_sobolev_energy_integral
#print axioms actual_complex_whole_space_H1_iff_distributional
#print axioms actual_complex_H1_dirichlet_distributional
#print axioms actual_complex_H1_wave_projection_injective
end LiebFiniteSpinSewing
