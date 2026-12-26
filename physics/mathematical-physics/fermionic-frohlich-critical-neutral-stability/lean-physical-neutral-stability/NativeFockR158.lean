import NativeFockR157
import LondonActualGlobalSpinDomain

noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

abbrev PhysicalReadIndex (ι:Type*)[Fintype ι](q:ℕ):=(ι→Fin q)×Bool

def physicalScalarRead {q:ℕ}(k:PhysicalReadIndex ι q):ComplexSpinTensor ι q→L[ℝ]ℝ:=
  if k.2 then physicalSpinReReadout k.1 else physicalSpinImReadout k.1

theorem physical_scalar_read_re {q:ℕ}(s:ι→Fin q)(a:ComplexSpinTensor ι q):
    physicalScalarRead (s,true) a=(a s).re:=rfl

theorem physical_scalar_read_im {q:ℕ}(s:ι→Fin q)(a:ComplexSpinTensor ι q):
    physicalScalarRead (s,false) a=(a s).im:=rfl

def physicalWeakJointGraph {q n:ℕ}(g:PhysicalSectorGraph ι q n):Prop:=
  ∀ (j:ι×Fin 3)(L:ComplexSpinTensor ι q→L[ℝ]ℝ),
    londonWeakDirectional (physicalSectorMeasure ι n) (electronicDirection j.1 (physBasis j.2),(0:Sector n))
      (fun x=>L (g.1 x)) (fun x=>L ((g.2 j) x))

theorem physical_trunc_cutoff_perm {n:ℕ}(m:ℕ)(π:Equiv.Perm ι)(τ:Equiv.Perm (Fin n))(x:PhysicalJointSpace ι n):
    londonTruncCutoff (physicalJointBump 1) m (physicalJointPerm π τ x)=
      londonTruncCutoff (physicalJointBump 1) m x:=by
  unfold londonTruncCutoff
  exact physical_joint_bump_perm 1 π τ (londonTruncScale m•x)

theorem physical_vector_core_compact {q n:ℕ}(F:PhysicalJointSpace ι n→ComplexSpinTensor ι q)
    (h:∀s:ι→Fin q,HasCompactSupport (fun x=>F x s)):HasCompactSupport F:=by
  let U:Set (PhysicalJointSpace ι n):=⋃s:ι→Fin q,tsupport (fun x=>F x s)
  have hU:IsCompact U:=isCompact_iUnion h
  apply HasCompactSupport.of_support_subset_isCompact hU
  intro x hx
  by_contra hxU
  apply hx
  ext s
  by_contra hs
  exact hxU (mem_iUnion.mpr ⟨s,subset_tsupport _ hs⟩)

/-- Common smoothing approximates all electronic weak derivatives and all
complex spin components, preserving both actual electronic exchange and
phonon permutation symmetries on the joint physical sector. -/
theorem physical_weak_joint_graph_smooth_approx [Nonempty ι]
    {q n:ℕ}(g:PhysicalSectorGraph ι q n)(hW:physicalWeakJointGraph g)
    (hA:physicalAEFermionic g.1)(hB:physicalAEBosonic g.1)
    {ε:ℝ}(he:0<ε):
    ∃F:PhysicalSectorTest ι q n,
      (∀k:PhysicalReadIndex ι q,(∫x,(physicalScalarRead k (F.value x)-physicalScalarRead k (g.1 x))^2 ∂physicalSectorMeasure ι n)<ε)∧
      (∀k:PhysicalReadIndex ι q,∀j:ι×Fin 3,
        (∫x,(physicalScalarRead k (F.jet j x)-physicalScalarRead k ((g.2 j) x))^2 ∂physicalSectorMeasure ι n)<ε):=by
  let μ:=physicalSectorMeasure ι n
  let K:=PhysicalReadIndex ι q
  let J:=ι×Fin 3
  let f:K→PhysicalJointSpace ι n→ℝ:=fun k x=>physicalScalarRead k (g.1 x)
  let D:K→J→PhysicalJointSpace ι n→ℝ:=fun k j x=>physicalScalarRead k ((g.2 j) x)
  let v:J→PhysicalJointSpace ι n:=fun j=>(electronicDirection j.1 (physBasis j.2),0)
  have hf:∀k:K,MemLp (f k) 2 μ:=fun k=>(physicalScalarRead k).comp_memLp g.1
  have hD:∀k:K,∀j:J,MemLp (D k j) 2 μ:=fun k j=>(physicalScalarRead k).comp_memLp (g.2 j)
  letI : MeasurableSpace (ComplexSpinTensor ι q) := borel _
  letI : BorelSpace (ComplexSpinTensor ι q) := ⟨rfl⟩
  have hfm:∀k:K,Measurable (f k):=fun k=>(physicalScalarRead k).continuous.measurable.comp (Lp.stronglyMeasurable g.1).measurable
  have hDm:∀k:K,∀j:J,Measurable (D k j):=fun k j=>(physicalScalarRead k).continuous.measurable.comp (Lp.stronglyMeasurable (g.2 j)).measurable
  have HW:∀k:K,∀j:J,londonWeakDirectional μ (v j) (f k) (D k j):=fun k j=>hW j (physicalScalarRead k)
  let χ:=physicalJointBump (ι:=ι) (n:=n) 1
  have hχ:=physical_joint_bump_smooth (ι:=ι) (n:=n) 1
  have hχS:=physical_joint_bump_compact (ι:=ι) (n:=n) 1 (by norm_num)
  obtain ⟨m,δ,hδ,hApprox⟩:=actual_london_common_weak_H1_approx μ f D v hf hD hfm hDm HW χ hχ hχS
    (physical_joint_bump_zero 1) (physical_joint_bump_range 1) he
  let φ:=physicalJointMollifier (ι:=ι) (n:=n) δ
  have hφ:=physical_joint_mollifier_properties (ι:=ι) (n:=n) δ hδ
  let α:=londonTruncCutoff χ m
  have hα:ContDiff ℝ 1 α:=(london_trunc_cutoff_properties χ hχ hχS m).1
  have H0:=hApprox φ hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2
  let G:=fun k:K=>londonScalarConvolution μ (fun x=>α x*f k x) φ
  have hG:∀k:K,ContDiff ℝ 1 (G k)∧HasCompactSupport (G k)∧(∫x,(G k x-f k x)^2 ∂μ)<ε:=H0.1
  have hDG:∀k:K,∀j:J,(∫x,(fderiv ℝ (G k) x (v j)-D k j x)^2 ∂μ)<ε:=H0.2
  let F:=physicalSmoothedWave g.1 α φ
  have hParts(x:PhysicalJointSpace ι n)(s:ι→Fin q):
      (F x s).re=G (s,true) x∧(F x s).im=G (s,false) x:=
    london_smooth_spin_value_reim μ α φ (fun y s=>g.1 y s) hα.continuous hφ.1.continuous hφ.2.1
      (physical_spin_component_memLp g.1) x s
  have hRead(k:K):(fun x=>physicalScalarRead k (F x))=G k:=by
    obtain ⟨s,b⟩:=k
    cases b
    · funext x;exact (hParts x s).2
    · funext x;exact (hParts x s).1
  have hFC(s:ι→Fin q):ContDiff ℝ 1 (fun x=>F x s)∧HasCompactSupport (fun x=>F x s):=by
    apply london_complex_core_of_parts
    · rw [show (fun x=>(F x s).re)=G (s,true) from hRead (s,true)];exact (hG (s,true)).1
    · rw [show (fun x=>(F x s).im)=G (s,false) from hRead (s,false)];exact (hG (s,false)).1
    · rw [show (fun x=>(F x s).re)=G (s,true) from hRead (s,true)];exact (hG (s,true)).2.1
    · rw [show (fun x=>(F x s).im)=G (s,false) from hRead (s,false)];exact (hG (s,false)).2.1
  have hSmooth:ContDiff ℝ 1 F:=contDiff_piLp' (p:=2) (fun s=>(hFC s).1)
  have hCompact:HasCompactSupport F:=physical_vector_core_compact F (fun s=>(hFC s).2)
  have hFerm:ComplexFermionic F:=physical_smooth_fermion g.1 hA α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  have hBos:∀X,Bosonic (fun z=>F (X,z)):=physical_smooth_boson g.1 hB α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  let FT:PhysicalSectorTest ι q n:={value:=F,smooth:=hSmooth,compact:=hCompact,fermionic:=hFerm,bosonic:=hBos}
  refine ⟨FT,?_,?_⟩
  · intro k
    change (∫x,(physicalScalarRead k (F x)-f k x)^2 ∂μ)<ε
    simp_rw [show ∀x,physicalScalarRead k (F x)=G k x from congrFun (hRead k)]
    exact (hG k).2.2
  · intro k j
    have hm(x:PhysicalJointSpace ι n):
        physicalScalarRead k (FT.jet j x)=fderiv ℝ (G k) x (v j):=by
      rw [←hRead k]
      unfold PhysicalSectorTest.jet
      change physicalScalarRead k (fderiv ℝ F x (v j))=_
      change _=fderiv ℝ (physicalScalarRead k∘F) x (v j)
      rw [fderiv_comp x (physicalScalarRead k).differentiableAt (hSmooth.differentiable le_rfl x),
        (physicalScalarRead k).fderiv,ContinuousLinearMap.comp_apply]
    simp_rw [hm]
    exact hDG k j

end NeutralFrohlichFock
