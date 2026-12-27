import FrohlichActualSectorHilbert
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

/-- Actual compact smooth fermion/boson sector waves are dense in the
whole physical L² symmetry space. There is no H¹ input for the target:
use the zero directional derivative only in simultaneous smoothing. -/
theorem actual_physical_sector_l2_dense {q n:ℕ}(g:PhysicalSectorL2 ι q n)
    (hA:physicalAEFermionic g)(hB:physicalAEBosonic g)(ε:ℝ)(he:0<ε):
    ∃F:PhysicalSectorTest ι q n,‖F.graph.1-g‖<ε:=by
  let μ:=physicalSectorMeasure ι n
  let K:=PhysicalReadIndex ι q
  let C:ℝ:=Fintype.card K+1
  have hC:0<C:=by dsimp [C];positivity
  let e:ℝ:=(ε/2)^2/C
  have he':0<e:=div_pos (sq_pos_of_pos (half_pos he)) hC
  let f:K→PhysicalJointSpace ι n→ℝ:=fun k x=>physicalScalarRead k (g x)
  let D:K→Unit→PhysicalJointSpace ι n→ℝ:=fun _ _ _=>0
  let v:Unit→PhysicalJointSpace ι n:=fun _=>0
  have hf:∀k:K,MemLp (f k) 2 μ:=fun k=>(physicalScalarRead k).comp_memLp g
  have hD:∀k:K,∀j:Unit,MemLp (D k j) 2 μ:=fun _ _=>MemLp.zero
  letI : MeasurableSpace (ComplexSpinTensor ι q) := borel _
  letI : BorelSpace (ComplexSpinTensor ι q) := ⟨rfl⟩
  have hfm:∀k:K,Measurable (f k):=fun k=>(physicalScalarRead k).continuous.measurable.comp (Lp.stronglyMeasurable g).measurable
  have hDm:∀k:K,∀j:Unit,Measurable (D k j):=fun _ _=>measurable_const
  have HW:∀k:K,∀j:Unit,londonWeakDirectional μ (v j) (f k) (D k j):=by
    intro k j φ hφ hc
    simp [v,D]
  let χ:=physicalJointBump (ι:=ι) (n:=n) 1
  have hχ:=physical_joint_bump_smooth (ι:=ι) (n:=n) 1
  have hχS:=physical_joint_bump_compact (ι:=ι) (n:=n) 1 (by norm_num)
  obtain ⟨m,δ,hδ,hApprox⟩:=actual_london_common_weak_H1_approx μ f D v hf hD hfm hDm HW χ hχ hχS
    (physical_joint_bump_zero 1) (physical_joint_bump_range 1) he'
  let φ:=physicalJointMollifier (ι:=ι) (n:=n) δ
  have hφ:=physical_joint_mollifier_properties (ι:=ι) (n:=n) δ hδ
  let α:=londonTruncCutoff χ m
  have hα:ContDiff ℝ 1 α:=(london_trunc_cutoff_properties χ hχ hχS m).1
  have H0:=hApprox φ hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2
  let G:=fun k:K=>londonScalarConvolution μ (fun x=>α x*f k x) φ
  have hG:∀k:K,ContDiff ℝ 1 (G k)∧HasCompactSupport (G k)∧(∫x,(G k x-f k x)^2 ∂μ)<e:=H0.1
  let F:=physicalSmoothedWave g α φ
  have hParts(x:PhysicalJointSpace ι n)(s:ι→Fin q):
      (F x s).re=G (s,true) x∧(F x s).im=G (s,false) x:=
    london_smooth_spin_value_reim μ α φ (fun y s=>g y s) hα.continuous hφ.1.continuous hφ.2.1
      (physical_spin_component_memLp g) x s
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
  have hFerm:ComplexFermionic F:=physical_smooth_fermion g hA α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  have hBos:∀X,Bosonic (fun z=>F (X,z)):=physical_smooth_boson g hB α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  let FT:PhysicalSectorTest ι q n:={value:=F,smooth:=hSmooth,compact:=hCompact,fermionic:=hFerm,bosonic:=hBos}
  have hErr(k:K):(∫ x,(physicalScalarRead k (F x)-physicalScalarRead k (g x))^2 ∂μ)<e:=by
    change (∫ x,(physicalScalarRead k (F x)-f k x)^2 ∂μ)<e
    simp_rw [show ∀x,physicalScalarRead k (F x)=G k x from congrFun (hRead k)]
    exact (hG k).2.2
  have H:=physical_readout_l2_error FT.value (physical_sector_test_memLp FT).1 g
  have h1:‖FT.graph.1-g‖^2≤(ε/2)^2:=by
    change ‖(physical_sector_test_memLp FT).1.toLp FT.value-g‖^2≤_
    rw [H]
    calc
      _≤∑ _k:K,e:=Finset.sum_le_sum (fun k _=>(hErr k).le)
      _=(Fintype.card K:ℝ)*e:=by simp [nsmul_eq_mul]
      _≤C*e:=mul_le_mul_of_nonneg_right (by dsimp [C];linarith) he'.le
      _=(ε/2)^2:=by dsimp [e];field_simp
  exact ⟨FT,((sq_le_sq₀ (norm_nonneg _) (half_pos he).le).mp h1).trans_lt (by linarith)⟩

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_physical_sector_l2_dense
