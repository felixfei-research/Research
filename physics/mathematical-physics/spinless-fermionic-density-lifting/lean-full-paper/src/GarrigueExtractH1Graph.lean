import GarriguePurifiedH1Graph

set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {κ:Type*} [DecidableEq κ] [Countable κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => complexFermionGraph
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "Z" => ActualH1Ambient N d K
local notation "L" => Lp ℂ 2 (volume:Measure X)
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

def graphExtractClass (z:Z) (j:κ) : ActualH1Ambient N d ℂ :=
  actualGraphMap ((purifyCoordCLM j).restrictScalars ℝ) z

theorem graphExtractClass_fst (z:Z) (j:κ) : (graphExtractClass z j).1=purifyCoord j z.1 := rfl

theorem graphExtractClass_snd (z:Z) (j:κ) (i:I) : (graphExtractClass z j).2 i=purifyCoord j (z.2 i) := rfl

theorem graphExtractClass_alternating (z:Z)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) :
    complexAlternatingClass (graphExtractClass z j).1 := by
  intro σ
  have h:=purifyCoord_ae j z.1
  filter_upwards [h,(actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae h,ha σ] with x hx hy hz
  change purifyCoord j z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • purifyCoord j z.1 x
  rw [hy,hx,hz]
  rfl

def graphExtractOne {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) : V Ω := by
  let v := graphExtractClass z j
  let t : complexH1HilbertSubspace Ω :=
    ⟨complexGraphHilbertEquiv.symm v,by
      change complexGraphHilbertEquiv (complexGraphHilbertEquiv.symm v)∈actualH1ZeroSet Ω
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact actualGraphMap_H1 _ hz⟩
  refine ⟨t,?_⟩
  change complexAlternatingClass (complexH1ValueMap Ω t)
  have he:complexH1ValueMap Ω t=v.1:=by
    change (complexGraphHilbertEquiv (complexGraphHilbertEquiv.symm v)).1=v.1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [he]
  exact graphExtractClass_alternating z ha j

theorem graphExtractOne_class {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) :
    complexFermionClass (graphExtractOne z hz ha j)=graphExtractClass z j := by
  change complexGraphHilbertEquiv (complexGraphHilbertEquiv.symm (graphExtractClass z j))=_
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem graphExtractOne_value {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) :
    complexFermionValueMap Ω (graphExtractOne z hz ha j)=purifyCoord j z.1 :=
  congrArg Prod.fst (graphExtractOne_class z hz ha j)

theorem graphExtractOne_jet {Ω:Set X} (z:Z) (hz:z∈actualH1ZeroSet Ω)
    (ha:∀ σ:Equiv.Perm (Fin (N+1)),∀ᵐ x:X ∂volume,
      z.1 (actualPhysicalPermute σ x)=actualRealPermutationSign σ • z.1 x) (j:κ) (i:I) :
    complexFermionJetMap Ω i (graphExtractOne z hz ha j)=purifyCoord j (z.2 i) :=
  congrArg (fun a:ActualH1Ambient N d ℂ=>a.2 i) (graphExtractOne_class z hz ha j)

#print axioms graphExtractOne_class
#print axioms graphExtractOne_value
#print axioms graphExtractOne_jet
end GarrigueFull
