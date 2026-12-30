import IwaniecActualHodgeLpRealExtension
import Mathlib.MeasureTheory.Measure.OpenPos
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Metric Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local instance : InnerProductSpace ℝ W:=InnerProductSpace.rclikeToReal ℂ W
variable (p:ℝ≥0∞) [Fact (1≤p)]
local notation "L" => Lp W p (volume:Measure V)

def actualComplexDegreeLp (k:ℕ) : Submodule ℂ L :=
  LinearMap.ker (((actualDegreeProjection k).compLpL p volume)-ContinuousLinearMap.id ℂ L).toLinearMap

theorem actual_complex_degree_Lp_mem_iff (k:ℕ) (f:L) :
    f∈actualComplexDegreeLp p k ↔ ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x) := by
  rw [actualComplexDegreeLp,LinearMap.mem_ker]
  change (actualDegreeProjection k).compLp f-f=0 ↔ _
  rw [sub_eq_zero,actual_Lp_degree_projection_fixed_iff]

def actualRealLpSubmodule : Submodule ℝ L :=
  LinearMap.ker ((actualExteriorConj.compLpL p volume)-ContinuousLinearMap.id ℝ L).toLinearMap

theorem actual_real_Lp_mem_iff (f:L) :
    f∈actualRealLpSubmodule p ↔ ∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0 := by
  rw [actualRealLpSubmodule,LinearMap.mem_ker]
  change actualExteriorConj.compLp f-f=0 ↔ _
  rw [sub_eq_zero,actual_Lp_conj_fixed_iff]

def actualRealDegreeLp (k:ℕ) : Submodule ℝ L :=
  (actualComplexDegreeLp p k).restrictScalars ℝ ⊓ actualRealLpSubmodule p

theorem actual_real_degree_Lp_mem_iff (k:ℕ) (f:L) :
    f∈actualRealDegreeLp p k ↔
      (∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x)) ∧
      (∀ᵐ x:V ∂volume,actualComplexExteriorImag (f x)=0) := by
  rw [actualRealDegreeLp,Submodule.mem_inf]
  change (f∈actualComplexDegreeLp p k ∧ f∈actualRealLpSubmodule p) ↔ _
  rw [actual_complex_degree_Lp_mem_iff,actual_real_Lp_mem_iff]

theorem actual_real_degree_Lp_nonzero (k:ℕ) (hk:k≤n+1) :
    ∃ f:L, f∈actualRealDegreeLp p k ∧ 0<‖f‖ := by
  classical
  obtain ⟨D,_,hD⟩:=Finset.exists_subset_card_eq (s:=(Finset.univ:Finset I)) (n:=k) (by simpa using hk)
  let z:W:=WithLp.toLp 2 (fun A:Finset I=>if A=D then (1:ℂ) else 0)
  have hz:z≠0 := by
    intro h
    have he:=congrArg (fun x:W=>x D) h
    change (if D=D then (1:ℂ) else 0)=0 at he
    simp at he
  have hzd:ActualComplexExteriorDegree k z := by
    intro A hA
    change (if A=D then (1:ℂ) else 0)=0
    have he:A≠D:=by intro h; exact hA (h ▸ hD)
    simp [he]
  have hzr:actualComplexExteriorImag z=0 := by
    apply PiLp.ext
    intro A
    change ((if A=D then (1:ℂ) else 0).im)=0
    split_ifs <;> simp
  let B:=ball (0:V) 1
  let g:V→W:=B.indicator (fun _=>z)
  have hBt:volume B≠⊤:=(measure_mono (ball_subset_closedBall (x:=(0:V)) (ε:=1))).trans_lt
    (isCompact_closedBall _ _).measure_lt_top |>.ne
  have hg:MemLp g p volume:=memLp_indicator_const p isOpen_ball.measurableSet z (Or.inr hBt)
  let f:=hg.toLp g
  have hf:f∈actualRealDegreeLp p k := by
    rw [actual_real_degree_Lp_mem_iff]
    constructor
    · filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
      by_cases h:x∈B
      · simpa [g,h] using hzd
      · simp [g,h,ActualComplexExteriorDegree]
    · filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
      by_cases h:x∈B
      · simpa [g,h] using hzr
      · simp [g,h,actualComplexExteriorImag]; rfl
  refine ⟨f,hf,norm_pos_iff.mpr ?_⟩
  intro hzero
  have he:f=ᵐ[volume] g:=hg.coeFn_toLp
  rw [hzero] at he
  have hzAE:g=ᵐ[volume] (0:V→W):=he.symm.trans (Lp.coeFn_zero W p volume)
  have hM:∀ᵐ x:V ∂volume,x∉B := by
    filter_upwards [hzAE] with x hx
    intro h
    exact hz (by simpa [g,h] using hx)
  rw [ae_iff] at hM
  have hB0:volume B=0:=by simpa using hM
  exact (Metric.measure_ball_pos volume (0:V) zero_lt_one).ne' hB0

#print axioms IwaniecMartin.actualComplexDegreeLp
#print axioms IwaniecMartin.actual_complex_degree_Lp_mem_iff
#print axioms IwaniecMartin.actualRealLpSubmodule
#print axioms IwaniecMartin.actual_real_Lp_mem_iff
#print axioms IwaniecMartin.actualRealDegreeLp
#print axioms IwaniecMartin.actual_real_degree_Lp_mem_iff
#print axioms IwaniecMartin.actual_real_degree_Lp_nonzero
end IwaniecMartin
