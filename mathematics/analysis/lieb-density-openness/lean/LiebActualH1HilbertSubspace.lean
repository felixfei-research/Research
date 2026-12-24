import LiebActualH1AlternatingSubspace

/-! The true H¹ Hilbert norm is the finite L² sum of the value
and Cartesian derivative norms. The original product-class topology
is transported by actual continuous linear equivalences; the
fermionic subspace is closed and complete for this Hilbert norm. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2048
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "L" => Lp V 2 (volume:Measure X)
local notation "W" => WithLp 2 (L × PiLp 2 (fun _ : I=>L))

def actualH1HilbertEquiv : W≃L[ℝ] Z :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L (PiLp 2 (fun _ : I=>L))).trans
    ((ContinuousLinearEquiv.refl ℝ L).prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I=>L)))

def actualFermionHilbertSubspace (Ω:Set E) : Submodule ℝ W :=
  (actualFermionLinearSubmodule Ω).comap (actualH1HilbertEquiv (m:=m) (d:=d) (s:=s) (K:=K)).toLinearEquiv.toLinearMap

theorem actual_fermion_Hilbert_subspace_closed (Ω:Set E) :
    IsClosed (actualFermionHilbertSubspace (m:=m) (s:=s) (K:=K) Ω : Set W) :=
  (actual_fermion_linear_submodule_closed Ω).preimage actualH1HilbertEquiv.continuous

instance (Ω:Set E) : CompleteSpace (actualFermionHilbertSubspace (m:=m) (s:=s) (K:=K) Ω) := by
  letI : IsClosed (actualFermionHilbertSubspace (m:=m) (s:=s) (K:=K) Ω : Set W) :=
    actual_fermion_Hilbert_subspace_closed Ω
  exact IsClosed.completeSpace_coe

local notation "M" => actualFermionHilbertSubspace (m:=m) (s:=s) (K:=K)

def actualFermionHilbertClass {Ω:Set E} (z:M Ω) : Z := actualH1HilbertEquiv z.1

theorem actual_fermion_Hilbert_class_mem {Ω:Set E} (z:M Ω) :
    (actualFermionHilbertClass z)∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧
    actualAlternatingClass (actualFermionHilbertClass z).1 :=
  (actual_fermion_linear_submodule_member Ω _).mp z.2

theorem actual_fermion_Hilbert_value_injective {Ω:Set E} :
    Function.Injective (fun z:M Ω=>(actualFermionHilbertClass z).1) := by
  intro a b he
  change (actualFermionHilbertClass a).1=(actualFermionHilbertClass b).1 at he
  let A:=actualH1GraphRep (actualPhysicalProductDomain (m+1) Ω) (actualFermionHilbertClass a) (actual_fermion_Hilbert_class_mem a).1
  let B:=actualH1GraphRep (actualPhysicalProductDomain (m+1) Ω) (actualFermionHilbertClass b) (actual_fermion_Hilbert_class_mem b).1
  have ha:=actual_H1_graph_rep_ambient (actualPhysicalProductDomain (m+1) Ω) (actualFermionHilbertClass a) (actual_fermion_Hilbert_class_mem a).1
  have hb:=actual_H1_graph_rep_ambient (actualPhysicalProductDomain (m+1) Ω) (actualFermionHilbertClass b) (actual_fermion_Hilbert_class_mem b).1
  have hV : A.value=ᵐ[volume] B.value := by
    have h1: A.value=ᵐ[volume] (actualFermionHilbertClass a).1 := (actual_H1_ambient_class_ae A _ ha).1
    have h2: B.value=ᵐ[volume] (actualFermionHilbertClass b).1 := (actual_H1_ambient_class_ae B _ hb).1
    exact h1.trans ((by rw [he] : (⇑(actualFermionHilbertClass a).1)=ᵐ[volume] (actualFermionHilbertClass b).1).trans h2.symm)
  have hAB:=actual_H1_ambient_eq_of_classes A B hV (actual_config_graph_value_determines_jet A B hV)
  apply Subtype.ext
  apply actualH1HilbertEquiv.injective
  exact ha.symm.trans (hAB.trans hb)

theorem actual_fermion_Hilbert_nonzero_value {Ω:Set E} (z:M Ω) (hz:z≠0) :
    (actualFermionHilbertClass z).1≠0 := by
  intro hv
  apply hz
  apply actual_fermion_Hilbert_value_injective
  change (actualFermionHilbertClass z).1=(actualH1HilbertEquiv (m:=m) (d:=d) (s:=s) (K:=K) 0).1
  rw [map_zero]
  exact hv

#print axioms actual_fermion_Hilbert_subspace_closed
#print axioms actual_fermion_Hilbert_class_mem
#print axioms actual_fermion_Hilbert_value_injective
#print axioms actual_fermion_Hilbert_nonzero_value
end LiebFiniteSpinSewing
