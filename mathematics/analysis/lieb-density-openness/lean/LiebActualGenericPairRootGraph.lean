import LiebActualPairLipschitzStrong

/-! Actual fixed-positive-ε residual b approximation in the physical
scalar Dirichlet root graph. Its literal compact-C1 approximants are
compositions of the input compact approximants; all value and jet
limits follow from the proved uniform scalar bounds. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_generic_pair_root_graph (Ω : Set X) (r s : ActualPhysicalRootApprox d)
    (hr : ActualRootDirichletSupported Ω r) (hs : ActualRootDirichletSupported Ω s)
    (A AR AS : ℝ→ℝ→ℝ)
    (C L : ℝ) (hC : 0≤C) (hL : 0≤L)
    (hFC : Continuous (fun p : ℝ×ℝ=>A p.1 p.2))
    (hRC : Continuous (fun p : ℝ×ℝ=>AR p.1 p.2))
    (hSC : Continuous (fun p : ℝ×ℝ=>AS p.1 p.2))
    (hA0 : ∀ r s,|A r s|≤|s|)
    (hZero : A 0 0=0)
    (hB : ∀ r s,|AR r s|≤C ∧ |AS r s|≤C)
    (hLip : ∀ r s r' s',|A r s-A r' s'|≤L*(|r-r'|+|s-s'|))
    (hDer : ∀ (u v : ℝ→ℝ) (t du dv : ℝ),HasDerivAt u du t→HasDerivAt v dv t→
      HasDerivAt (fun x=>A (u x) (v x)) (AR (u t) (v t)*du+AS (u t) (v t)*dv) t) :
    ∃ B : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω B ∧
      B.f=(fun x=>A (r.f x) (s.f x)) ∧
      B.df=(fun j x=>AR (r.f x) (s.f x)*r.df j x+AS (r.f x) (s.f x)*s.df j x) := by
  have hCS := And.intro hRC hSC
  let F (u v : X→ℝ) x := A (u x) (v x)
  let R (u v : X→ℝ) (x : X) := AR (u x) (v x)
  let S (u v : X→ℝ) (x : X) := AS (u x) (v x)
  let B0 := F r.f s.f
  let Bn n := F (r.approx n) (s.approx n)
  let D0 j x := R r.f s.f x*r.df j x+S r.f s.f x*s.df j x
  let Dn n j x := R (r.approx n) (s.approx n) x*r.approxJet n j x+S (r.approx n) (s.approx n) x*s.approxJet n j x
  have hFM (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v) : Measurable (F u v) := by
    change Measurable ((fun p : ℝ×ℝ=>A p.1 p.2) ∘ fun x=> (u x,v x))
    exact hFC.measurable.comp (hu.prodMk hv)
  have hRM (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v) : Measurable (R u v) := by
    change Measurable ((fun p : ℝ×ℝ=>AR p.1 p.2) ∘ fun x=> (u x,v x))
    exact hCS.1.measurable.comp (hu.prodMk hv)
  have hSM (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v) : Measurable (S u v) := by
    change Measurable ((fun p : ℝ×ℝ=>AS p.1 p.2) ∘ fun x=> (u x,v x))
    exact hCS.2.measurable.comp (hu.prodMk hv)
  have hrn n : MemLp (r.approx n) 2 := (r.approxContinuous n).memLp_of_hasCompactSupport (r.approxCompact n)
  have hsn n : MemLp (s.approx n) 2 := (s.approxContinuous n).memLp_of_hasCompactSupport (s.approxCompact n)
  have hdr n j : MemLp (r.approxJet n j) 2 := (r.approxJetContinuous n j).memLp_of_hasCompactSupport (r.approxJetCompact n j)
  have hds n j : MemLp (s.approxJet n j) 2 := (s.approxJetContinuous n j).memLp_of_hasCompactSupport (s.approxJetCompact n j)
  have hFMp (u v : X→ℝ) (hu : Measurable u) (hv : Measurable v) (hV : MemLp v 2) : MemLp (F u v) 2 := by
    apply hV.of_le_mul (hFM u v hu hv).aestronglyMeasurable (c:=1)
    filter_upwards [] with x
    change ‖F u v x‖≤1*‖v x‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul]
    exact hA0 _ _
  have hRMp (u v Du : X→ℝ) (hu : Measurable u) (hv : Measurable v) (hDu : MemLp Du 2) :
      MemLp (fun x=>R u v x*Du x) 2 :=
    actual_fixed_real_multiplier_memLp volume _ _ (hRM u v hu hv).aestronglyMeasurable hDu C
      (fun x=>by simpa only [Real.norm_eq_abs] using (hB (u x) (v x)).1)
  have hSMp (u v Dv : X→ℝ) (hu : Measurable u) (hv : Measurable v) (hDv : MemLp Dv 2) :
      MemLp (fun x=>S u v x*Dv x) 2 :=
    actual_fixed_real_multiplier_memLp volume _ _ (hSM u v hu hv).aestronglyMeasurable hDv C
      (fun x=>by simpa only [Real.norm_eq_abs] using (hB (u x) (v x)).2)
  have hB0 : MemLp B0 2 := hFMp _ _ r.fMeasure s.fMeasure s.fMem
  have hBn n : MemLp (Bn n) 2 := hFMp _ _ (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hsn n)
  have hD0 j : MemLp (D0 j) 2 := (hRMp _ _ _ r.fMeasure s.fMeasure (r.dfMem j)).add (hSMp _ _ _ r.fMeasure s.fMeasure (s.dfMem j))
  have hDn n j : MemLp (Dn n j) 2 := (hRMp _ _ _ (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hdr n j)).add
    (hSMp _ _ _ (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hds n j))
  have hBc n : Continuous (Bn n) := hFC.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))
  have hDc n j : Continuous (Dn n j) :=
    (((hCS.1.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))).mul (r.approxJetContinuous n j)).add
    ((hCS.2.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))).mul (s.approxJetContinuous n j)))
  have hSupp n : ∃ S : Set X,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,Bn n x=0 ∧ ∀ j,Dn n j x=0 := by
    obtain ⟨Sr,hSr,hSrsub,hSr0⟩ := hr n
    obtain ⟨Ss,hSs,hSssub,hSs0⟩ := hs n
    refine ⟨Sr∪Ss,hSr.union hSs,union_subset hSrsub hSssub,?_⟩
    intro x hx
    have hR := hSr0 x (fun h=>hx (Or.inl h))
    have hS := hSs0 x (fun h=>hx (Or.inr h))
    refine ⟨?_,fun j=>?_⟩
    · change A (r.approx n x) (s.approx n x)=0
      rw [hR.1,hS.1,hZero]
    · change R (r.approx n) (s.approx n) x*r.approxJet n j x+S (r.approx n) (s.approx n) x*s.approxJet n j x=0
      rw [hR.2 j,hS.2 j,mul_zero,mul_zero,add_zero]
  have hBcomp n : HasCompactSupport (Bn n) := by
    obtain ⟨T,hT,_,h0⟩ := hSupp n; exact HasCompactSupport.intro hT (fun x hx=>(h0 x hx).1)
  have hDcomp n j : HasCompactSupport (Dn n j) := by
    obtain ⟨T,hT,_,h0⟩ := hSupp n; exact HasCompactSupport.intro hT (fun x hx=>(h0 x hx).2 j)
  have hBstrong : Tendsto (fun n=>∫ x,(Bn n x-B0 x)^2) atTop (𝓝 0) := by
    have hR n := (memLp_two_iff_integrable_sq ((hrn n).sub r.fMem).aestronglyMeasurable).mp ((hrn n).sub r.fMem)
    have hS n := (memLp_two_iff_integrable_sq ((hsn n).sub s.fMem).aestronglyMeasurable).mp ((hsn n).sub s.fMem)
    have hB n := (memLp_two_iff_integrable_sq ((hBn n).sub hB0).aestronglyMeasurable).mp ((hBn n).sub hB0)
    exact actual_lipschitz_pair_L2_strong volume (A) L hL
      hLip r.approx s.approx r.f s.f hR hS hB r.approxStrong s.approxStrong
  have hDstrong j : Tendsto (fun n=>∫ x,(Dn n j x-D0 j x)^2) atTop (𝓝 0) := by
    let Ar (p : ℝ×ℝ) := AR p.1 p.2
    let As (p : ℝ×ℝ) := AS p.1 p.2
    have hR := actual_signed_pair_multiplier_strong volume Ar hCS.1 C hC (fun p=>(hB p.1 p.2).1)
      r.approx s.approx (fun n=>r.approxJet n j) r.f s.f (r.df j) hrn hsn (fun n=>hdr n j) r.fMem s.fMem (r.dfMem j)
      r.approxStrong s.approxStrong (r.approxJetStrong j)
    have hS := actual_signed_pair_multiplier_strong volume As hCS.2 C hC (fun p=>(hB p.1 p.2).2)
      r.approx s.approx (fun n=>s.approxJet n j) r.f s.f (s.df j) hrn hsn (fun n=>hds n j) r.fMem s.fMem (s.dfMem j)
      r.approxStrong s.approxStrong (s.approxJetStrong j)
    let U n x := R (r.approx n) (s.approx n) x*r.approxJet n j x
    let V n x := S (r.approx n) (s.approx n) x*s.approxJet n j x
    let u x := R r.f s.f x*r.df j x
    let v x := S r.f s.f x*s.df j x
    have hu := hRMp _ _ _ r.fMeasure s.fMeasure (r.dfMem j)
    have hv := hSMp _ _ _ r.fMeasure s.fMeasure (s.dfMem j)
    have hU n := hRMp _ _ _ (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hdr n j)
    have hV n := hSMp _ _ _ (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hds n j)
    have h := actual_L2_addition_from_strong volume U V u v (fun n=>(hU n).aestronglyMeasurable)
      (fun n=>(hV n).aestronglyMeasurable) hu.aestronglyMeasurable hv.aestronglyMeasurable
      (fun n=>(memLp_two_iff_integrable_sq_norm (hU n).aestronglyMeasurable).mp (hU n))
      (fun n=>(memLp_two_iff_integrable_sq_norm (hV n).aestronglyMeasurable).mp (hV n))
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
      (by simpa only [Real.norm_eq_abs,sq_abs,U,R,u,Ar] using hR)
      (by simpa only [Real.norm_eq_abs,sq_abs,V,S,v,As] using hS)
    simpa only [Real.norm_eq_abs,sq_abs,U,V,u,v,Dn,D0] using h
  let B : ActualPhysicalRootApprox d := {
    f := B0
    df := D0
    approx := Bn
    approxJet := Dn
    fMeasure := hFM _ _ r.fMeasure s.fMeasure
    dfMeasure := fun j=>((hRM _ _ r.fMeasure s.fMeasure).mul (r.dfMeasure j)).add ((hSM _ _ r.fMeasure s.fMeasure).mul (s.dfMeasure j))
    fMem := hB0
    dfMem := hD0
    approxContinuous := hBc
    approxJetContinuous := hDc
    approxCompact := hBcomp
    approxJetCompact := hDcomp
    approxDerivative := fun n j z t=>hDer
      (fun x=>r.approx n (j.insertNth x z)) (fun x=>s.approx n (j.insertNth x z))
      t (r.approxJet n j (j.insertNth t z)) (s.approxJet n j (j.insertNth t z))
      (r.approxDerivative n j z t) (s.approxDerivative n j z t)
    approxStrong := hBstrong
    approxJetStrong := hDstrong }
  exact ⟨B,hSupp,rfl,rfl⟩

#print axioms actual_generic_pair_root_graph
end LiebFiniteSpinSewing
