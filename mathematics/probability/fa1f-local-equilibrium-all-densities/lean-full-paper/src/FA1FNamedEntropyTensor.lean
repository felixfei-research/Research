import FA1FRingMixingAnalytic
import FA1FEntropyComparison
import FA1FFinitePiTensor
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem namedFiniteEntropyVariance_proved : NamedFiniteEntropyVariance := by
  intro X inst π h hh hπ Hπ Hmin f
  simpa [finEntropy,finVar,finMean] using weighted_entropy_variance_comparison π f h hh hπ Hπ Hmin

theorem namedFiniteTensorization_proved : NamedFiniteTensorization := by
  classical
  intro X inst k π hπ Hπ F
  constructor
  · simpa [finVar,finMean,weightedVariance,weightedMean,productWeight] using
      weightedVariance_pi_tensor π hπ Hπ k F
  · simpa [finEntropy,finMean,weightedEntropy,weightedMean,productWeight] using
      weightedEntropy_pi_tensor π hπ Hπ k F

#print axioms namedFiniteEntropyVariance_proved
#print axioms namedFiniteTensorization_proved
end FA1FLine
