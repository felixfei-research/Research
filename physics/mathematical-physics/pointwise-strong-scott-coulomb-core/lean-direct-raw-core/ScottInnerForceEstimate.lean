import ScottTaggedGradientGraph

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def tagGradientCross (a:Space→ℝ)(P:Fin 3→Space→V)(x:Space):V:=
  ∑ i:Fin 3,realDirDeriv a (tagBasis i) x • P i x

def cutoffDerivative (a:Space→ℝ)(U:Space→V)(P:Fin 3→Space→V)(i:Fin 3)(x:Space):V:=
  realDirDeriv a (tagBasis i) x • U x+a x • P i x

theorem tag_gradient_cross_pointwise (a:Space→ℝ)(P:Fin 3→Space→V)(x:Space):
    ‖tagGradientCross a P x‖^2≤realGradientSq a x*(∑ i:Fin 3,‖P i x‖^2) :=by
  let v:Fin 3→ℝ:=fun i=>realDirDeriv a (tagBasis i) x
  let p:Fin 3→ℝ:=fun i=>‖P i x‖
  have hnorm:‖tagGradientCross a P x‖≤∑ i:Fin 3,|v i| * p i:=by
    unfold tagGradientCross
    simpa [v,p,norm_smul,Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i:Fin 3=>realDirDeriv a (tagBasis i) x • P i x)
  have hcs:=Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i:Fin 3=>|v i|) p
  simp only [sq_abs] at hcs
  have h1:=pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))] at h1
  simpa [v,p,realGradientSq,Real.norm_eq_abs,sq_abs] using h1

theorem tag_gradient_cross_memLp (a:Space→ℝ){D:ℝ}(ha:TagCutoff a D)
    (P:Fin 3→Space→V)(hP:∀ i,MemLp (P i) 2 volume):
    MemLp (tagGradientCross a P) 2 volume :=by
  unfold tagGradientCross
  apply memLp_finset_sum
  intro i _
  exact bounded_real_weight_memLp _ (cutoff_dir_continuous a ha.smooth i).aestronglyMeasurable
    ha.nonnegBound (ae_of_all _ (cutoff_dir_bound a ha i)) _ (hP i)

/-- The outer cutoff equals 1 with derivative zero on the support of the
inner cutoff derivative. This is a geometric condition on fixed cutoffs,
not a physical energy hypothesis. -/
def NestedDerivativeCutoffs (a b:Space→ℝ):Prop:=
  ∀ x i,realDirDeriv b (tagBasis i) x≠0→
    a x=1 ∧ realDirDeriv a (tagBasis i) x=0

theorem nested_gradient_cross_eq (U:Space→V)(P:Fin 3→Space→V)(a b:Space→ℝ)
    (hn:NestedDerivativeCutoffs a b):
    tagGradientCross b P=tagGradientCross b (cutoffDerivative a U P) :=by
  funext x
  unfold tagGradientCross
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:realDirDeriv b (tagBasis i) x=0
  · simp [h]
  · obtain ⟨ha,hd⟩:=hn x i h
    simp [cutoffDerivative,ha,hd]

theorem tag_gradient_cross_integral_bound (a b:Space→ℝ){Db:ℝ}(hb:TagCutoff b Db)
    (U:Space→V)(P:Fin 3→Space→V)
    (hP:∀ i,MemLp (P i) 2 volume)
    (hQ:∀ i,MemLp (cutoffDerivative a U P i) 2 volume)
    (hn:NestedDerivativeCutoffs a b):
    (∫ x:Space,‖tagGradientCross b P x‖^2)≤Db^2*(∑ i:Fin 3,∫ x:Space,‖cutoffDerivative a U P i x‖^2) :=by
  have hg:=tag_gradient_cross_memLp b hb P hP
  have hQint (i:Fin 3):Integrable (fun x:Space=>‖cutoffDerivative a U P i x‖^2):=
    (memLp_two_iff_integrable_sq_norm (hQ i).1).mp (hQ i)
  have hsum:Integrable (fun x:Space=>∑ i:Fin 3,‖cutoffDerivative a U P i x‖^2):=
    integrable_finset_sum _ (fun i _=>hQint i)
  rw [←integral_finset_sum _ (fun i _=>hQint i),←integral_const_mul]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hg.1).mp hg) (hsum.const_mul _)
  apply ae_of_all
  intro x
  rw [nested_gradient_cross_eq U P a b hn]
  refine (tag_gradient_cross_pointwise b (cutoffDerivative a U P) x).trans ?_
  rw [←cutoffSlope_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cutoffSlope_nonneg b x) (hb.slopeBound x) 2)
    (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem tagLaplacian_continuous (a:Space→ℝ)(ha:ContDiff ℝ 2 a):Continuous (tagLaplacian a):=by
  unfold tagLaplacian
  apply continuous_finset_sum
  intro i _
  exact ((smooth_realDirDeriv_contDiff a ha (tagBasis i)).continuous_fderiv (by norm_num)).clm_apply continuous_const

def physicalInnerForce (U:Space→V)(b N:Space→ℝ)(P:Fin 3→Space→V)(x:Space):V:=
  N x • (b x • U x) - (2:ℝ) • tagGradientCross b P x - tagLaplacian b x • U x

def tagNuclearForceCoeff (C D:ℝ):ℝ:=4*C^2*tagCaccEnergyCoeff C D+C^2

def tagUniformForceCoeff (C Da Db L:ℝ):ℝ:=
  3*tagNuclearForceCoeff C Db+12*Db^2*tagCaccEnergyCoeff C Da+3*L^2

theorem norm_force_three_terms_sq (A B C:V):
    ‖A-(2:ℝ) • B-C‖^2≤3*‖A‖^2+12*‖B‖^2+3*‖C‖^2 :=by
  have h1:‖A-(2:ℝ) • B-C‖≤‖A‖+2*‖B‖+‖C‖:=by
    calc
      _≤‖A-(2:ℝ) • B‖+‖C‖:=norm_sub_le _ _
      _≤(‖A‖+‖(2:ℝ) • B‖)+‖C‖:=add_le_add_right (norm_sub_le _ _) _
      _=_:=by simp [norm_smul,Real.norm_eq_abs]
  have hh:=pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A‖-2*‖B‖),sq_nonneg (‖A‖-‖C‖),sq_nonneg (2*‖B‖-‖C‖)]

set_option maxHeartbeats 1500000 in
/-- Uniform local physical force inequality from the actual tested
tagged equation and fixed nested cutoffs, using weighted nuclear Hardy,
the actual gradient graph energy, and actual inner commutator terms.
The finite-system physical domain, positivity and graph approximation
conditions are input, but neither a uniform gradient nor force bound is. -/
theorem actual_uniform_inner_force {ι:Type*} [Fintype ι]
    (U T Ta Tb A W:Space→V)(seq:ℕ→Space→V)(P:Fin 3→Space→V)
    (a b:Space→ℝ){Da Db C L:ℝ}(ha:TagCutoff a Da)(hb:TagCutoff b Db)
    (hC:0≤C)(hL:0≤L)
    (hn:NestedDerivativeCutoffs a b)
    (hLb:∀ x,|tagLaplacian b x|≤L)
    (hLs:∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0)
    (h:TagGraphApprox U T seq)
    (hoa:TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seq n x))
    (hob:TagGraphApprox (fun x=>b x • U x) Tb (fun n x=>b x • seq n x))
    (hP:TagGradientApprox P seq)
    (z:ι→ℝ)(c:ι→Space)(hz:∀ j,0≤z j)
    (hEq:∀ᵐ x ∂volume,T x+A x+W x=tagNuclearPotential z c x • U x)
    (hApos:∀ᵐ x ∂volume,0≤⟪U x,A x⟫_ℝ)
    (hWpos:∀ᵐ x ∂volume,0≤⟪U x,W x⟫_ℝ)
    (hCoulomb:(∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z c x|≤C) :
    (∫ x:Space,‖b x • U x‖^2)≤tagLocalMass U ∧
    MemLp (physicalInnerForce U b (tagNuclearPotential z c) P) 2 volume ∧
    (∫ x:Space,‖physicalInnerForce U b (tagNuclearPotential z c) P x‖^2)≤
      tagUniformForceCoeff C Da Db L*tagLocalMass U :=by
  let f:=fun x=>b x • U x
  let F:=physicalInnerForce U b (tagNuclearPotential z c) P
  let N:=tagNuclearPotential z c
  let M:=tagLocalMass U
  have hM:0≤M:=tagLocalMass_nonneg U
  have hEOuter:=actual_cutoff_uniform_energy U T Ta A W seq a ha hC h hoa z c hz hEq hApos hWpos hCoulomb
  have hEInner:=actual_cutoff_uniform_energy U T Tb A W seq b hb hC h hob z c hz hEq hApos hWpos hCoulomb
  have hQ:TagGradientApprox (cutoffDerivative a U P) (fun n x=>a x • seq n x):=
    actual_cutoff_gradient_approx U T seq P a ha h hP
  have hOuterGrad:=actual_graph_gradient_energy _ Ta (fun n x=>a x • seq n x) _ hoa hQ
  have hCross:=tag_gradient_cross_integral_bound a b hb U P hP.mem hQ.mem hn
  have hCrossBound:(∫ x:Space,‖tagGradientCross b P x‖^2)≤Db^2*tagCaccEnergyCoeff C Da*M:=by
    rw [←hOuterGrad] at hCross
    exact hCross.trans (by simpa [M,mul_assoc] using mul_le_mul_of_nonneg_left hEOuter (sq_nonneg Db))
  have hCrossLp:=tag_gradient_cross_memLp b hb P hP.mem
  have hNf:=actual_tag_nuclear_memLp_bound f Tb (fun n x=>b x • seq n x) hob.hU hob.hT hob.smooth hob.mem hob.memT hob.err hob.errT z c hz
  have hNbound:(∫ x:Space,‖N x • f x‖^2)≤tagNuclearForceCoeff C Db*M:=by
    unfold tagNuclearForceCoeff
    rcases hCoulomb with hCharge|hBound
    · have h0:0≤∑ j,z j:=Finset.sum_nonneg (fun i _=>hz i)
      have he:=actual_tag_graph_energy_nonneg f Tb (fun n x=>b x • seq n x) hob
      have htemp:(∫ x:Space,‖N x • f x‖^2)≤4*C^2*(∫ x:Space,⟪f x,Tb x⟫_ℝ):=
        hNf.2.trans (by gcongr)
      exact htemp.trans (by nlinarith [mul_le_mul_of_nonneg_left hEInner (by positivity :0≤4*C^2),mul_nonneg (sq_nonneg C) hM])
    · have hh:0≤tagCaccEnergyCoeff C Db:=by unfold tagCaccEnergyCoeff;positivity
      exact (nuclear_local_bounded_mul U b hb h.hU N (actual_tag_nuclearPotential_measurable z c) hC hBound).2.trans
        (by nlinarith [mul_nonneg (mul_nonneg (by positivity :0≤4*C^2) hh) hM])
  have hLap:=weighted_tag_local_mass U h.hU (tagLaplacian b) (tagLaplacian_continuous b hb.smooth).aestronglyMeasurable
    hL (ae_of_all _ hLb) (ae_of_all _ hLs)
  have hLaplp:=hLap.1
  have hFlp:MemLp F 2 volume:=(hNf.1.sub (hCrossLp.const_smul (2:ℝ))).sub hLaplp
  refine ⟨cutoff_mass_bound U h.hU b hb,hFlp,?_⟩
  have hIntF:Integrable (fun x:Space=>‖F x‖^2):=(memLp_two_iff_integrable_sq_norm hFlp.1).mp hFlp
  have hIntN:Integrable (fun x:Space=>3*‖N x • f x‖^2):=((memLp_two_iff_integrable_sq_norm hNf.1.1).mp hNf.1).const_mul _
  have hIntCross:Integrable (fun x:Space=>12*‖tagGradientCross b P x‖^2):=((memLp_two_iff_integrable_sq_norm hCrossLp.1).mp hCrossLp).const_mul _
  have hIntLap:Integrable (fun x:Space=>3*‖tagLaplacian b x • U x‖^2):=((memLp_two_iff_integrable_sq_norm hLaplp.1).mp hLaplp).const_mul _
  have hFle:(∫ x:Space,‖F x‖^2)≤∫ x:Space,3*‖N x • f x‖^2+12*‖tagGradientCross b P x‖^2+3*‖tagLaplacian b x • U x‖^2:=by
    apply integral_mono_ae hIntF ((hIntN.add hIntCross).add hIntLap)
    exact ae_of_all _ (fun x=>norm_force_three_terms_sq (N x • f x) (tagGradientCross b P x) (tagLaplacian b x • U x))
  have hAdd:(∫ x:Space,3*‖N x • f x‖^2+12*‖tagGradientCross b P x‖^2+3*‖tagLaplacian b x • U x‖^2)=
      (∫ x:Space,3*‖N x • f x‖^2+12*‖tagGradientCross b P x‖^2)+∫ x:Space,3*‖tagLaplacian b x • U x‖^2:=
    integral_add (hIntN.add hIntCross) hIntLap
  have hAdd2:(∫ x:Space,3*‖N x • f x‖^2+12*‖tagGradientCross b P x‖^2)=
      (∫ x:Space,3*‖N x • f x‖^2)+∫ x:Space,12*‖tagGradientCross b P x‖^2:=
    integral_add hIntN hIntCross
  rw [hAdd,hAdd2,integral_const_mul,integral_const_mul,integral_const_mul] at hFle
  change (∫ x:Space,‖F x‖^2)≤tagUniformForceCoeff C Da Db L*M
  unfold tagUniformForceCoeff
  nlinarith [hFle,hNbound,hCrossBound,hLap.2]

end
end ScottFourier
#print axioms ScottFourier.actual_uniform_inner_force
