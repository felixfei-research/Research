import LiebActualH1ClosureGraph

/-! A genuine smooth-test closure state has a supported physical
graph representative. Ambient class convergence is exactly strong
value and all Cartesian jet convergence, and scalar nonnegative a.e.
root representatives can be made pointwise nonnegative without
changing classes, jets or underlying supported approximation. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d H

def actualH1GraphRep (Ω : Set X) (z : Z) (hz : z∈actualH1ZeroSet (H:=H) Ω) :=
  Classical.choose (actual_H1_zero_state_graph Ω z hz)

theorem actual_H1_graph_rep_spec (Ω : Set X) (z : Z) (hz : z∈actualH1ZeroSet (H:=H) Ω) :
    (actualH1GraphRep Ω z hz).value=(fun x=>z.1 x) ∧
    (actualH1GraphRep Ω z hz).jet=(fun i x=>z.2 i x) ∧
    ActualConfigDirichletSupported Ω (actualH1GraphRep Ω z hz) :=
  let h := Classical.choose_spec (actual_H1_zero_state_graph Ω z hz)
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem actual_H1_ambient_class_ae (F : ActualPhysicalConfigApprox N d H) (z:Z) (he:F.ambient=z) :
    F.value=ᵐ[volume] z.1 ∧ ∀ i,F.jet i=ᵐ[volume] z.2 i := by
  have hv := congrArg Prod.fst he
  have hj i : F.ambient.2 i=z.2 i := congrArg (fun q:Z=>q.2 i) he
  constructor
  · have h := F.valueMem.coeFn_toLp
    change (fun x=>(F.ambient.1) x)=ᵐ[volume] F.value at h
    rw [hv] at h
    exact h.symm
  · intro i
    have h := (F.jetMem i).coeFn_toLp
    change (fun x=>(F.ambient.2 i) x)=ᵐ[volume] F.jet i at h
    rw [hj i] at h
    exact h.symm

theorem actual_H1_ambient_eq_of_classes (F G : ActualPhysicalConfigApprox N d H)
    (hv : F.value=ᵐ[volume] G.value) (hj : ∀ i,F.jet i=ᵐ[volume] G.jet i) : F.ambient=G.ambient := by
  apply Prod.ext
  · apply Lp.ext
    exact F.valueMem.coeFn_toLp.trans (hv.trans G.valueMem.coeFn_toLp.symm)
  · funext i
    apply Lp.ext
    exact (F.jetMem i).coeFn_toLp.trans ((hj i).trans (G.jetMem i).coeFn_toLp.symm)

theorem actual_H1_graph_rep_ambient (Ω : Set X) (z : Z) (hz : z∈actualH1ZeroSet (H:=H) Ω) :
    (actualH1GraphRep Ω z hz).ambient=z := by
  let F := actualH1GraphRep Ω z hz
  have h := actual_H1_graph_rep_spec Ω z hz
  apply Prod.ext
  · apply Lp.ext
    exact F.valueMem.coeFn_toLp.trans (Eventually.of_forall fun x=>congrFun h.1 x)
  · funext i
    apply Lp.ext
    exact (F.jetMem i).coeFn_toLp.trans (Eventually.of_forall fun x=>congrFun (congrFun h.2.1 i) x)

theorem actual_H1_ambient_strong_iff (F : ℕ→ActualPhysicalConfigApprox N d H) (G : ActualPhysicalConfigApprox N d H) :
    Tendsto (fun n=>(F n).ambient) atTop (𝓝 G.ambient) ↔
      Tendsto (fun n=>∫ x,‖(F n).value x-G.value x‖^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0) := by
  constructor
  · intro h
    have hV := (continuous_fst.tendsto G.ambient).comp h
    have hJ i := ((continuous_apply i).comp continuous_snd).tendsto G.ambient |>.comp h
    exact ⟨actual_toLp_squared_integral_from_strong volume (fun n=>(F n).value) G.value
      (fun n=>(F n).valueMem) G.valueMem hV,fun i=>actual_toLp_squared_integral_from_strong volume
      (fun n=>(F n).jet i) (G.jet i) (fun n=>(F n).jetMem i) (G.jetMem i) (hJ i)⟩
  · rintro ⟨hV,hJ⟩
    have h := actual_toLp_strong_from_squared_integral volume (fun n=>(F n).value) G.value
      (fun n=>(F n).valueMem) G.valueMem hV
    have h' i := actual_toLp_strong_from_squared_integral volume (fun n=>(F n).jet i) (G.jet i)
      (fun n=>(F n).jetMem i) (G.jetMem i) (hJ i)
    exact h.prodMk_nhds (tendsto_pi_nhds.mpr h')

def actualNonnegativeRootRepresentative (A : ActualPhysicalRootApprox d) (ha : ∀ᵐ x ∂volume,0≤A.f x) :
    ActualPhysicalRootApprox d := by
  let f x := max (A.f x) 0
  have hf : Measurable f := A.fMeasure.max measurable_const
  have hEq : ∀ᵐ x ∂volume,f x=A.f x := ha.mono fun x hx=>max_eq_left hx
  have hM : MemLp f 2 := by
    apply A.fMem.of_le_mul hf.aestronglyMeasurable (c:=1)
    filter_upwards [hEq] with x hx
    rw [hx,one_mul]
  refine { A with f:=f, fMeasure:=hf, fMem:=hM, approxStrong:=?_ }
  apply A.approxStrong.congr'
  filter_upwards [] with n
  apply integral_congr_ae
  filter_upwards [hEq] with x hx
  rw [hx]

theorem actual_nonnegative_root_rep_spec (A : ActualPhysicalRootApprox d) (ha : ∀ᵐ x ∂volume,0≤A.f x) :
    (∀ x,0≤(actualNonnegativeRootRepresentative A ha).f x) ∧
    (actualNonnegativeRootRepresentative A ha).f=ᵐ[volume] A.f ∧
    (actualNonnegativeRootRepresentative A ha).df=A.df :=
  ⟨fun x=>le_max_right _ _,ha.mono fun x hx=>max_eq_left hx,rfl⟩

theorem actual_nonnegative_root_rep_supported (Ω : Set E) (A : ActualPhysicalRootApprox d) (ha : ∀ᵐ x ∂volume,0≤A.f x)
    (hA : ActualRootDirichletSupported Ω A) :
    ActualRootDirichletSupported Ω (actualNonnegativeRootRepresentative A ha) := hA

#print axioms actual_H1_graph_rep_spec
#print axioms actual_H1_ambient_class_ae
#print axioms actual_H1_ambient_eq_of_classes
#print axioms actual_H1_graph_rep_ambient
#print axioms actual_H1_ambient_strong_iff
#print axioms actual_nonnegative_root_rep_spec
#print axioms actual_nonnegative_root_rep_supported
end LiebFiniteSpinSewing
