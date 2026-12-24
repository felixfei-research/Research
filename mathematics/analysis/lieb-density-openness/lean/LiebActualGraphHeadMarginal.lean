import LiebActualPhysicalSpinTubeDensitySplit

/-! Actual head/tail decomposition of a physical compact-domain Sobolev graph.
The measure is precisely the Haar product, the chosen first-particle jets
are the original Cartesian jets, and the compact configuration supports
give genuine compact supports in the retained domain for all marginal fibres. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_head_cons_continuous : Continuous (actualPhysicalConsSplit N d) := by
  apply continuous_pi
  intro i
  by_cases h : i=0
  · subst i
    have he : ∀ p : E×Y,(actualPhysicalConsSplit N d p) 0=p.1 := by
      intro p; rcases p with ⟨x,y⟩; simp [actual_physical_cons_split_apply]
    simpa only [he] using (continuous_fst : Continuous (fun p : E×Y=>p.1))
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
    rw [←hk]
    have he : ∀ p : E×Y,(actualPhysicalConsSplit N d p) ((0:Fin (N+1)).succAbove k)=p.2 k := by
      intro p; rcases p with ⟨x,y⟩
      rw [actual_physical_cons_split_apply]
      simp [Fin.succAbove_zero]
    simpa only [he] using ((continuous_apply k).comp continuous_snd : Continuous (fun p : E×Y=>p.2 k))

theorem actual_head_cons_inverse_apply (x : X) :
    (actualPhysicalConsSplit N d).symm x=(x 0,Fin.tail x) := by
  apply (actualPhysicalConsSplit N d).injective
  simp [actual_physical_cons_split_apply,Fin.cons_self_tail]

theorem actual_head_cons_inverse_continuous : Continuous (actualPhysicalConsSplit N d).symm := by
  have he : (⇑(actualPhysicalConsSplit N d).symm)=(fun x : X=>(x 0,Fin.tail x)) := funext actual_head_cons_inverse_apply
  rw [he]
  exact (continuous_apply 0).prodMk (continuous_pi (fun j=>continuous_apply j.succ))

theorem actual_head_cons_compact (f : X→H) (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : E×Y=>f (actualPhysicalConsSplit N d p)) := by
  let e := actualPhysicalConsSplit N d
  let C := e.symm '' tsupport f
  have hC : IsCompact C := hf.isCompact.image actual_head_cons_inverse_continuous
  apply HasCompactSupport.intro hC
  intro p hp
  have h : e p∉tsupport f := fun h=>hp ⟨e p,h,e.symm_apply_apply p⟩
  by_contra hn
  exact h (subset_closure hn)

def ActualPhysicalConfigApprox.headField (F : ActualPhysicalConfigApprox N d H) :
    ActualFullSobolevField (volume : Measure Y) d H := by
  let e := actualPhysicalConsSplit N d
  let hp := actual_physical_cons_split_measure N d
  refine {
    value := fun p=>F.value (e p)
    jet := fun j p=>F.jet (0,j) (e p)
    approx := fun n p=>F.approx n (e p)
    approxJet := fun j n p=>F.approxJet n (0,j) (e p)
    valueMem := F.valueMem.comp_measurePreserving hp
    jetMem := fun j=>(F.jetMem (0,j)).comp_measurePreserving hp
    approxContinuous := fun n=>(F.approxContinuous n).comp actual_head_cons_continuous
    approxJetContinuous := fun j n=>(F.approxJetContinuous n (0,j)).comp actual_head_cons_continuous
    approxCompact := fun n=>actual_head_cons_compact _ (F.approxCompact n)
    approxJetCompact := fun j n=>actual_head_cons_compact _ (F.approxJetCompact n (0,j))
    approxDerivative := ?_
    approxStrong := ?_
    approxJetStrong := ?_ }
  · intro j n z t y
    simpa only [e,actual_physical_cons_split_apply,Fin.insertNth_zero] using F.approxDerivative n (0,j) y z t
  · apply F.approxStrong.congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖F.approx n x-F.value x‖^2)).symm
  · intro j
    apply (F.approxJetStrong (0,j)).congr'
    filter_upwards [] with n
    exact (hp.integral_comp e.measurableEmbedding (fun x=>‖F.approxJet n (0,j) x-F.jet (0,j) x‖^2)).symm

theorem actual_head_field_domain_support (Ω : Set E) (F : ActualPhysicalConfigApprox N d H)
    (h : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F) :
    ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,∀ y : Y,
      F.headField.approx n (x,y)=0 ∧ ∀ j,F.headField.approxJet j n (x,y)=0 := by
  intro n
  obtain ⟨C,hC,hSub,hz⟩ := h n
  let S := (fun x : X=>x 0) '' C
  refine ⟨S,hC.image (continuous_apply 0),?_,?_⟩
  · rintro x ⟨p,hp,rfl⟩
    exact hSub hp 0 (Set.mem_univ 0)
  · intro x hx y
    have hz' : Fin.cons x y∉C := by
      intro h'
      exact hx ⟨Fin.cons x y,h',by simp⟩
    have h0 := hz _ hz'
    simpa only [ActualPhysicalConfigApprox.headField,actual_physical_cons_split_apply] using
      (show F.approx n (Fin.cons x y)=0 ∧ ∀ j,F.approxJet n (0,j) (Fin.cons x y)=0 from
        ⟨h0.1,fun j=>h0.2 (0,j)⟩)

#print axioms actual_head_cons_continuous
#print axioms actual_head_cons_inverse_apply
#print axioms actual_head_cons_inverse_continuous
#print axioms actual_head_cons_compact
#print axioms ActualPhysicalConfigApprox.headField
#print axioms actual_head_field_domain_support
end LiebFiniteSpinSewing
