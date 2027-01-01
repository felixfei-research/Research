import RobinDivergentPairCompact
import RobinLocalizationScales
import RobinLocalizedTraceEnergy
import RobinSolidGapAllParameters
import RobinGlobalWeakBoth
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2500000
structure DivergentSequence where
  K:ℕ→DiameterAlignedBody
  β:ℕ→ℝ
  hβ:∀ n,0<β n
  hR:∀ n,alignedThickness (K n)≤alignedLocalizationRadius (K n) (β n)
  hLarge:∀ n,8≤(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)
  hρ:Tendsto (fun n=>alignedThickness (K n)/alignedLocalizationRadius (K n) (β n)) atTop (𝓝 0)
  hν:Tendsto (fun n=>(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n)) atTop atTop
  hGap:Tendsto (fun n=>alignedPhysicalGap (K n) (β n)) atTop (𝓝 0)
def DivergentSequence.subseq (s:DivergentSequence) (φ:ℕ→ℕ) (hφ:StrictMono φ):DivergentSequence:={
  K:=s.K∘φ
  β:=s.β∘φ
  hβ:=fun n=>s.hβ (φ n)
  hR:=fun n=>s.hR (φ n)
  hLarge:=fun n=>s.hLarge (φ n)
  hρ:=s.hρ.comp hφ.tendsto_atTop
  hν:=s.hν.comp hφ.tendsto_atTop
  hGap:=s.hGap.comp hφ.tendsto_atTop
}
structure DivergentEigenSequence where
  s:DivergentSequence
  u:∀ n,Fin 2→H1 (alignedRobinRegion (s.K n))
  V:Fin 2→Lp ℝ 2 (volume:Measure (Point 2))
  hO:Orthonormal ℝ V
  hOr:∀ n,Orthonormal ℝ (H1Mass (alignedRobinRegion (s.K n))∘u n)
  hEigen:∀ n (i:Fin 2),WeakRobinEigen (alignedRobinCentered (s.K n)) (s.β n) (robinEigenvalue (alignedRobinCentered (s.K n)) (s.β n) i.val) (u n i)
  hE:∀ n (i:Fin 2),(alignedLocalizationRadius (s.K n) (s.β n))^2*(robinEigenvalue (alignedRobinCentered (s.K n)) (s.β n) i.val-alignedThreshold (s.K n) (s.β n))≤divergentC
  hB:∀ n i,‖localizedLift (s.K n) (s.β n) (s.hβ n) (u n i)‖≤Real.sqrt (1+Real.pi^2+2*divergentC)
  hRem:∀ n i,‖alignedRemainderLp (s.K n) (s.β n) (H1Mass (alignedRobinRegion (s.K n)) (u n i))‖^2≤(divergentC/Real.pi^2)*(alignedThickness (s.K n)/alignedLocalizationRadius (s.K n) (s.β n))^2
  hV:∀ i,Tendsto (fun n=>globalH1Mass (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (u n i))) atTop (𝓝 (V i))
namespace DivergentEigenSequence
def E (d:DivergentEigenSequence) (n:ℕ) (i:Fin 2):ℝ:=robinEigenvalue (alignedRobinCentered (d.s.K n)) (d.s.β n) i.val
def M (d:DivergentEigenSequence):ℕ→Fin 2→Lp ℝ 2 (volume:Measure (Point 2)):=fun n i=>globalH1Mass (localizedRegion (d.s.K n) (d.s.β n) (d.s.hβ n)) (localizedLift (d.s.K n) (d.s.β n) (d.s.hβ n) (d.u n i))
theorem hMass (d:DivergentEigenSequence) (n:ℕ) (i:Fin 2):‖H1Mass (alignedRobinRegion (d.s.K n)) (d.u n i)‖=1:=(d.hOr n).norm_eq_one i
def subseq (d:DivergentEigenSequence) (φ:ℕ→ℕ) (hφ:StrictMono φ):DivergentEigenSequence:={
  s:=d.s.subseq φ hφ
  u:=fun n=>d.u (φ n)
  V:=d.V
  hO:=d.hO
  hOr:=fun n=>d.hOr (φ n)
  hEigen:=fun n=>d.hEigen (φ n)
  hE:=fun n=>d.hE (φ n)
  hB:=fun n=>d.hB (φ n)
  hRem:=fun n=>d.hRem (φ n)
  hV:=fun i=>(d.hV i).comp hφ.tendsto_atTop
}
theorem exists_of_sequence (s:DivergentSequence):Nonempty DivergentEigenSequence := by
  obtain ⟨u,φ,V,hφ,hO,hOr,hEigen,hE,hB,hRem,hV⟩:=divergent_pair_compact s.K s.β s.hβ s.hLarge s.hR
  exact ⟨⟨s.subseq φ hφ,fun n=>u (φ n),V,hO,fun n=>hOr (φ n),fun n=>hEigen (φ n),fun n=>hE (φ n),fun n=>hB (φ n),fun n=>hRem (φ n),hV⟩⟩
theorem hRemLimit (d:DivergentEigenSequence) (i:Fin 2):Tendsto (fun n=>‖alignedRemainderLp (d.s.K n) (d.s.β n) (H1Mass (alignedRobinRegion (d.s.K n)) (d.u n i))‖^2) atTop (𝓝 0):=by
  apply squeeze_zero (fun _=>sq_nonneg _) (fun n=>d.hRem n i)
  simpa using (d.s.hρ.pow 2).const_mul (divergentC/Real.pi^2)
end DivergentEigenSequence
#print axioms DivergentEigenSequence.exists_of_sequence
#print axioms DivergentEigenSequence.hRemLimit
end RobinFull
