import SteklovEnergyTrace
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
def steklovHarmonic (K : DiameterAlignedBody) :=
  @steklovGenericHarmonic (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (steklovEnergyTrace K)
def steklovHarmonicTrace (K : DiameterAlignedBody) :=
  @steklovGenericTrace (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (steklovEnergyTrace K)
def steklovHarmonicTraceInjective (K : DiameterAlignedBody) :=
  @steklov_generic_trace_injective (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (inferInstanceAs (CompleteSpace (steklovEnergySpace K))) (inferInstanceAs (CompleteSpace (SteklovTraceL2 K)))
    (steklovEnergyTrace K)
def steklovHarmonicTraceCompact (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier) :=
  @steklov_generic_trace_compact (steklovEnergySpace K) (SteklovTraceL2 K)
    (inferInstanceAs (NormedAddCommGroup (steklovEnergySpace K))) (inferInstanceAs (NormedAddCommGroup (SteklovTraceL2 K)))
    (inferInstanceAs (InnerProductSpace ℝ (steklovEnergySpace K))) (inferInstanceAs (InnerProductSpace ℝ (SteklovTraceL2 K)))
    (inferInstanceAs (CompleteSpace (steklovEnergySpace K))) (inferInstanceAs (CompleteSpace (SteklovTraceL2 K)))
    (steklovEnergyTrace K) (steklov_energy_trace_compact K hc)
#print axioms steklovHarmonicTraceInjective
#print axioms steklovHarmonicTraceCompact
end SharpSteklov
