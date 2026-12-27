import LondonActualSpinEnergyReadouts
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
abbrev LondonSpinL2 (μ:Measure LondonSpace)(S:Type*)[Fintype S][DecidableEq S]:=
  PiLp 2 (fun _:S→Fin 2=>Lp ℂ 2 (londonManyMeasure μ S))

theorem londonSpinL2_norm_sq (F:LondonSpinL2 μ S):‖F‖^2=∑σ:S→Fin 2,‖F σ‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),PiLp.inner_apply]
  change (∑σ:S→Fin 2,⟪F σ,F σ⟫_ℂ).re=_
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (F σ)).symm

def londonSpinL2Coord (σ:S→Fin 2):LondonSpinL2 μ S→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  (show LondonSpinL2 μ S→ₗ[ℂ] Lp ℂ 2 (londonManyMeasure μ S) from
    {toFun:=fun F=>F σ,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}).mkContinuous 1 (fun F=>by
      change ‖F σ‖≤1*‖F‖
      have H:‖F σ‖^2≤‖F‖^2:=by
        rw [londonSpinL2_norm_sq]
        exact Finset.single_le_sum (f:=fun t:S→Fin 2=>‖F t‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ σ)
      nlinarith only [H,norm_nonneg (F σ),norm_nonneg F])

lemma londonSpinL2Coord_apply (F:LondonSpinL2 μ S)(σ:S→Fin 2):londonSpinL2Coord μ σ F=F σ:=rfl

lemma londonSpinSpatialPreserving (π:Equiv.Perm S):
    MeasurePreserving (londonSpatialPerm (E:=LondonSpace) π) (londonManyMeasure μ S) (londonManyMeasure μ S):=by
  rw [←london_spatial_perm_equiv (E:=LondonSpace) π]
  exact london_assigned_preserving μ _ π

def londonSpinL2Spatial (π:Equiv.Perm S):Lp ℂ 2 (londonManyMeasure μ S)→ₗᵢ[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  Lp.compMeasurePreservingₗᵢ ℂ (londonSpatialPerm π) (londonSpinSpatialPreserving μ π)

def londonSpinL2Exchange (i j:S)(σ:S→Fin 2):LondonSpinL2 μ S→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  ((londonSpinL2Spatial μ (Equiv.swap i j)).toContinuousLinearMap.comp (londonSpinL2Coord μ (fun k=>σ (Equiv.swap i j k))))+
    londonSpinL2Coord μ σ

def londonSpinL2Eigen (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(σ:S→Fin 2):LondonSpinL2 μ S→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  (∑t:S→Fin 2,A σ t • londonSpinL2Coord μ t)-c•londonSpinL2Coord μ σ

/-- Exact physical constrained wavefunction space, as kernels of
continuous exchange and spin-matrix relations on true complex L². -/
def londonSpinL2Sector (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):Submodule ℂ (LondonSpinL2 μ S):=
  (⨅i:S,⨅j:S,⨅(_h:i≠j),⨅σ:S→Fin 2, LinearMap.ker (londonSpinL2Exchange μ i j σ).toLinearMap) ⊓
    (⨅σ:S→Fin 2,LinearMap.ker (londonSpinL2Eigen μ A c σ).toLinearMap)

lemma londonSpinL2Sector_mem (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ)(F:LondonSpinL2 μ S):
    F∈londonSpinL2Sector μ A c ↔
    (∀i j:S,i≠j→∀σ:S→Fin 2,londonSpinL2Exchange μ i j σ F=0)∧
    (∀σ:S→Fin 2,londonSpinL2Eigen μ A c σ F=0):=by
  simp [londonSpinL2Sector,Submodule.mem_iInf,LinearMap.mem_ker]

theorem londonSpinL2Sector_closed (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):
    IsClosed (londonSpinL2Sector μ A c:Set (LondonSpinL2 μ S)):=by
  have hEq:(londonSpinL2Sector μ A c:Set (LondonSpinL2 μ S))=
    (⋂i:S,⋂j:S,⋂(_h:i≠j),⋂σ:S→Fin 2,{F|londonSpinL2Exchange μ i j σ F=0}) ∩
      (⋂σ:S→Fin 2,{F|londonSpinL2Eigen μ A c σ F=0}):=by
    ext F; simp [londonSpinL2Sector_mem]
  rw [hEq]
  exact (isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_iInter (fun h=>isClosed_iInter (fun σ=>
    isClosed_eq (londonSpinL2Exchange μ i j σ).continuous continuous_const))))).inter
      (isClosed_iInter (fun σ=>isClosed_eq (londonSpinL2Eigen μ A c σ).continuous continuous_const))

instance londonSpinL2Sector_complete (A:(S→Fin 2)→(S→Fin 2)→ℂ)(c:ℂ):
    CompleteSpace (londonSpinL2Sector μ A c):=by
  letI:IsClosed (londonSpinL2Sector μ A c:Set (LondonSpinL2 μ S)):=londonSpinL2Sector_closed μ A c
  exact IsClosed.completeSpace_coe

#print axioms londonSpinL2_norm_sq
#print axioms londonSpinL2Sector_closed
end
end LondonLower
