import GarrigueCanonicalEnergyClosure

noncomputable section
open scoped InnerProductSpace Topology
open Filter
namespace GarrigueFull
variable {H V:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι κ:Type*}

def energyClosureGenericData (T:V→L[ℂ] H) (p:ℕ→lp (fun _:ι=>V) 2)
    (F:lp (fun _:κ=>V) 2→ℝ) (B:ℝ) : Prop :=
  ∃ q:ℕ→lp (fun _:κ=>V) 2,∃ v:lp (fun _:κ=>V) 2,∃ φ:ℕ→ℕ,
    StrictMono φ ∧ (∀ n,ensembleOperator (q n)=ensembleOperator (p n)) ∧
    Tendsto (fun n=>hilbertColumnMap T (q (φ n))) atTop (𝓝 (hilbertColumnMap T v)) ∧ F v≤B

theorem energyClosureGeneric_finalize (T:V→L[ℂ] H) (p:ℕ→lp (fun _:ι=>V) 2)
    (F:lp (fun _:κ=>V) 2→ℝ) (B:ℝ) (hData:energyClosureGenericData T p F B)
    (P:lp (fun _:κ=>V) 2→Prop)
    (hP:∀ (q:ℕ→lp (fun _:κ=>V) 2) (v:lp (fun _:κ=>V) 2) (φ:ℕ→ℕ),
      StrictMono φ→(∀ n,ensembleOperator (q n)=ensembleOperator (p n))→
      Tendsto (fun n=>hilbertColumnMap T (q (φ n))) atTop (𝓝 (hilbertColumnMap T v))→P v) :
    ∃ v:lp (fun _:κ=>V) 2,P v ∧ F v≤B := by
  obtain ⟨q,v,φ,hφ,hCov,hT,hE⟩:=hData
  exact ⟨v,hP q v φ hφ hCov hT,hE⟩

#print axioms energyClosureGeneric_finalize
end GarrigueFull
