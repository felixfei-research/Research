import SteklovHarmonicSpace
import SteklovTraceInfiniteRank
import SteklovGenericInfinite
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
theorem steklov_energy_trace_infinite_rank (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    (n : ℕ) : ∃ u : Fin n→steklovEnergySpace K, LinearIndependent ℝ (steklovEnergyTrace K ∘ u) := by
  let f := steklovProbePoly (steklovProbePoint K c (n:=n))
  let u (i : Fin n) : steklovH1 K :=
    ⟨steklovSmoothJet K (f i) (steklov_probe_poly_smooth _ i),Submodule.le_topologicalClosure _ ⟨_,steklov_probe_poly_smooth _ i,rfl⟩⟩
  refine ⟨fun i=>steklovEnergyEquiv K (u i),?_⟩
  have HV (i : Fin n) : steklovEnergyTrace K (steklovEnergyEquiv K (u i))=
      (steklov_trace_cont_memLp K (steklov_probe_poly_smooth _ i).continuous).toLp (f i) := by
    rw [steklov_energy_trace_actual]
    rfl
  simp only [Function.comp_def,HV]
  exact steklov_trace_poly_linearIndependent K hc n
def steklovHarmonicInfinite (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier) :=
  @steklov_generic_infinite (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (inferInstanceAs (CompleteSpace (steklovEnergySpace K))) (inferInstanceAs (CompleteSpace (SteklovTraceL2 K)))
    (steklovEnergyTrace K) (steklov_energy_trace_infinite_rank K hc)
#print axioms steklov_energy_trace_infinite_rank
#print axioms steklovHarmonicInfinite
end SharpSteklov
