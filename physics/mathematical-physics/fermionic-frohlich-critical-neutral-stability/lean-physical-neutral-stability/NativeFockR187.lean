import NativeFockR159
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


theorem physical_joint_radiusSq_Cinf {n:ℕ}:
    ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (physicalJointRadiusSq (ι:=ι) (n:=n)):=by
  unfold physicalJointRadiusSq
  apply ContDiff.add
  · exact ContDiff.sum (fun i _=>(contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ PhysSpace i).comp contDiff_fst))
  · exact ContDiff.sum (fun j _=>(contDiff_norm_sq ℝ).comp ((contDiff_apply ℝ PhysSpace j).comp contDiff_snd))

theorem physical_joint_bump_Cinf {n:ℕ}(r:ℝ):
    ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (physicalJointBump (ι:=ι) (n:=n) r):=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (physical_joint_radiusSq_Cinf.div_const _))

theorem physical_joint_mollifier_Cinf {n:ℕ}(r:ℝ):
    ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (physicalJointMollifier (ι:=ι) (n:=n) r):=
  contDiff_const.mul (physical_joint_bump_Cinf r)

/-- Common smoothing approximates all electronic weak derivatives and all
complex spin components, preserving both actual electronic exchange and
phonon permutation symmetries on the joint physical sector. -/
theorem physical_weak_joint_graph_Cinf_approx [Nonempty ι]
    {q n:ℕ}(g:PhysicalSectorGraph ι q n)(hW:physicalWeakJointGraph g)
    (hA:physicalAEFermionic g.1)(hB:physicalAEBosonic g.1)
    {ε:ℝ}(he:0<ε):
    ∃F:PhysicalSectorTest ι q n, ContDiff ℝ (↑(⊤:ENat):WithTop ENat) F.value ∧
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

  have hGinf(k:K):ContDiff ℝ (↑(⊤:ENat):WithTop ENat) (G k):=by
    let j:J:=(Classical.choice (inferInstance:Nonempty ι),0)
    have HT:=actual_london_global_weak_truncation μ (v j) (f k) (D k j) χ (hf k) (hD k j) (HW k j) hχ hχS (physical_joint_bump_zero 1) (physical_joint_bump_range 1)
    have hL:LocallyIntegrable (fun x=>α x*f k x) μ:=((HT.1 m).1).locallyIntegrable (by norm_num)
    unfold G londonScalarConvolution
    exact hφ.2.1.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hL (physical_joint_mollifier_Cinf δ)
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

  have hSmoothInf:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) F:=by
    apply contDiff_piLp' (p:=2)
    intro s
    have he:(fun x=>F x s)=(fun x=>((G (s,true) x):ℂ)+((G (s,false) x):ℂ)*Complex.I):=by
      funext x
      rw [←(hParts x s).1,←(hParts x s).2]
      exact (Complex.re_add_im _).symm
    rw [he]
    exact (Complex.ofRealCLM.contDiff.comp (hGinf _)).add ((Complex.ofRealCLM.contDiff.comp (hGinf _)).mul contDiff_const)
  have hCompact:HasCompactSupport F:=physical_vector_core_compact F (fun s=>(hFC s).2)
  have hFerm:ComplexFermionic F:=physical_smooth_fermion g.1 hA α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  have hBos:∀X,Bosonic (fun z=>F (X,z)):=physical_smooth_boson g.1 hB α φ (physical_trunc_cutoff_perm m) (physical_joint_mollifier_perm δ)
  let FT:PhysicalSectorTest ι q n:={value:=F,smooth:=hSmooth,compact:=hCompact,fermionic:=hFerm,bosonic:=hBos}
  refine ⟨FT,hSmoothInf,?_,?_⟩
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

theorem physical_weak_joint_graph_Cinf_reverse [Nonempty ι]{q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hW:physicalWeakJointGraph g)(hA:physicalAEFermionic g.1)(hB:physicalAEBosonic g.1):
    g∈closure {p:PhysicalSectorGraph ι q n | ∃F:PhysicalSectorTest ι q n,ContDiff ℝ (↑(⊤:ENat):WithTop ENat) F.value ∧ F.graph=p}:=by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let K:=PhysicalReadIndex ι q
  let C:ℝ:=Fintype.card K+1
  have hC:0<C:=by dsimp [C];positivity
  let δ:ℝ:=(ε/2)^2/C
  have hd:0<δ:=div_pos (sq_pos_of_pos (half_pos he)) hC
  obtain ⟨F,hInf,hF,hJ⟩:=physical_weak_joint_graph_Cinf_approx g hW hA hB hd
  have hBnd(f:K→ℝ)(hf:∀ k,f k<δ):(∑ k,f k)≤(ε/2)^2:=by
    calc
      (∑ k,f k)≤∑ _k:K,δ:=Finset.sum_le_sum (fun k _=>(hf k).le)
      _=(Fintype.card K:ℝ)*δ:=by simp [nsmul_eq_mul]
      _≤C*δ:=mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hd.le
      _=(ε/2)^2:=by dsimp [δ]; field_simp
  have h1:‖F.graph.1-g.1‖≤ε/2:=by
    change ‖(physical_sector_test_memLp F).1.toLp F.value-g.1‖≤ε/2
    have h:=physical_readout_l2_error F.value (physical_sector_test_memLp F).1 g.1
    have H:=hBnd _ hF
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos he).le).mp (h.trans_le H)
  have h2(j:ι×Fin 3):‖F.graph.2 j-g.2 j‖≤ε/2:=by
    change ‖((physical_sector_test_memLp F).2 j).toLp (F.jet j)-g.2 j‖≤ε/2
    have h:=physical_readout_l2_error (F.jet j) ((physical_sector_test_memLp F).2 j) (g.2 j)
    have H:=hBnd _ (fun k=>hJ k j)
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos he).le).mp (h.trans_le H)
  refine ⟨F.graph,⟨F,hInf,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  have hb:‖F.graph-g‖≤ε/2:=by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨h1,?_⟩
    apply (pi_norm_le_iff_of_nonneg (half_pos he).le).mpr
    exact h2
  exact hb.trans_lt (by linarith)

end NeutralFrohlichFock
