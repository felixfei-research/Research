import GarrigueOriginalLiftingOpen
import LiebActualComplexSobolevGraph

noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "L" => Lp ℂ 2 (volume:Measure X)
local notation "Z" => ActualH1Ambient N d ℂ
local notation "W" => WithLp 2 (L × PiLp 2 (fun _:I=>L))

def complexScalarRealMap (a:ℂ) : ℂ→L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℝ ℂ)

theorem complexScalarGraphMap_eq (a:ℂ) (z:Z) :
    actualGraphMap (complexScalarRealMap a) z=a • z := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(complexScalarRealMap a).coeFn_compLp z.1,Lp.coeFn_smul a z.1] with x hx hy
    change ((complexScalarRealMap a).compLp z.1) x=(a • z.1) x
    rw [hx,hy]
    rfl
  · funext i
    apply Lp.ext
    filter_upwards [(complexScalarRealMap a).coeFn_compLp (z.2 i),Lp.coeFn_smul a (z.2 i)] with x hx hy
    change ((complexScalarRealMap a).compLp (z.2 i)) x=(a • z.2 i) x
    rw [hx,hy]
    rfl

def complexH1ZeroSubmodule (Ω:Set X) : Submodule ℂ Z where
  carrier:=actualH1ZeroSet Ω
  zero_mem':=(actualH1ZeroSubmodule Ω).zero_mem
  add_mem':=fun h₁ h₂=>(actualH1ZeroSubmodule Ω).add_mem h₁ h₂
  smul_mem':=by
    intro a z hz
    rw [←complexScalarGraphMap_eq a z]
    exact actualGraphMap_H1 _ hz

def complexGraphHilbertEquiv : W ≃L[ℂ] Z :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ L (PiLp 2 (fun _:I=>L))).trans
    ((ContinuousLinearEquiv.refl ℂ L).prodCongr (PiLp.continuousLinearEquiv 2 ℂ (fun _:I=>L)))

def complexH1HilbertSubspace (Ω:Set X) : Submodule ℂ W :=
  (complexH1ZeroSubmodule Ω).comap (complexGraphHilbertEquiv (N:=N) (d:=d)).toLinearEquiv.toLinearMap

theorem complex_H1HilbertSubspace_closed (Ω:Set X) :
    IsClosed (complexH1HilbertSubspace Ω : Set W) :=
  (actual_H1_zero_closed Ω).preimage complexGraphHilbertEquiv.continuous

instance (Ω:Set X) : CompleteSpace (complexH1HilbertSubspace Ω) := by
  letI : IsClosed (complexH1HilbertSubspace Ω : Set W) := complex_H1HilbertSubspace_closed Ω
  exact IsClosed.completeSpace_coe

def complexGraphClass {Ω:Set X} (z:complexH1HilbertSubspace Ω) : Z :=
  complexGraphHilbertEquiv z.val

def complexH1ValueMap (Ω:Set X) : complexH1HilbertSubspace Ω→L[ℂ] L :=
  (ContinuousLinearMap.fst ℂ L (I→L)).comp
    (complexGraphHilbertEquiv.toContinuousLinearMap.comp (complexH1HilbertSubspace Ω).subtypeL)

theorem complexGraphClass_mem {Ω:Set X} (z:complexH1HilbertSubspace Ω) :
    complexGraphClass z∈actualH1ZeroSet Ω := z.property

theorem complexH1ValueMap_injective (Ω:Set X) : Function.Injective (complexH1ValueMap Ω) := by
  intro x y he
  have hx:complexGraphClass x∈actualH1ZeroSet Ω := x.property
  have hy:complexGraphClass y∈actualH1ZeroSet Ω := y.property
  have h := actual_complex_H1_wave_projection_injective Ω
    (a₁:=⟨complexGraphClass x,hx⟩) (a₂:=⟨complexGraphClass y,hy⟩)
    (show (complexGraphClass x).1=(complexGraphClass y).1 from he)
  apply Subtype.ext
  apply complexGraphHilbertEquiv.injective
  exact congrArg Subtype.val h

#print axioms complexScalarGraphMap_eq
#print axioms complex_H1HilbertSubspace_closed
#print axioms complexGraphClass_mem
#print axioms complexH1ValueMap_injective
end GarrigueFull
