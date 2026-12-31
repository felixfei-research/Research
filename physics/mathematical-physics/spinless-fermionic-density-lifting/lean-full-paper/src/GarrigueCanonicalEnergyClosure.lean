import GarrigueCanonicalGraphStrongLimit
import GarrigueColumnProbeEnergy

noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace GarrigueFull
variable {H V K:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ J:Type*} [Fintype J]

theorem canonicalEnergy_closure (T:V→L[ℂ] H) (hT:Function.Injective T) (F:J→V→L[ℂ] K)
    (p:ℕ→lp (fun _:ι=>V) 2) (M:ℝ) (hM:0≤M)
    (h:canonicalGraphStrongData T p κ M)
    (B:ℝ) (hB:0≤B) (hE:∀ n,columnProbeEnergy F (p n)≤B) :
    ∃ q:ℕ→lp (fun _:κ=>V) 2,∃ v:lp (fun _:κ=>V) 2,∃ φ:ℕ→ℕ,
      StrictMono φ ∧ (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧
      Tendsto (fun n=>hilbertColumnMap T (q (φ n))) atTop (𝓝 (hilbertColumnMap T v)) ∧
      columnProbeEnergy F v≤B := by
  obtain ⟨q,v,φ,hφ,hCov,hQN,hvN,hStrong⟩:=h
  have hQ n:columnProbeEnergy F (q n)≤B :=
    (columnProbeEnergy_covariance F (q n) (p n) (hCov n)).le.trans (hE n)
  exact ⟨q,v,φ,hφ,hCov,hStrong,columnProbeEnergy_lower F T hT (fun n=>q (φ n)) v M hM
    (fun n=>hQN (φ n)) hvN hStrong B hB (fun n=>hQ (φ n))⟩

#print axioms canonicalEnergy_closure
end GarrigueFull
