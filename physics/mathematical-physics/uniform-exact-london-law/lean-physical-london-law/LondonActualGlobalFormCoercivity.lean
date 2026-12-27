import LondonActualInfinitesimalCoulomb
import LondonActualGlobalWeakEnergyLimit

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S I:Type*}[Fintype S][DecidableEq S][Fintype I][DecidableEq I]

def londonGlobalCoreMass (f:(S→E)→ℂ):ℝ:=∫q,‖f q‖^2∂londonManyMeasure μ S
def londonGlobalCoreSiteKinetic (b:I→E)(f:(S→E)→ℂ)(i:S):ℝ:=
  ∑j:I,∫q,‖fderiv ℝ f q (Pi.single i (b j))‖^2∂londonManyMeasure μ S
def londonGlobalCoreKinetic (b:I→E)(f:(S→E)→ℂ):ℝ:=
  ∑i:S,londonGlobalCoreSiteKinetic μ b f i
def londonGlobalCoreEnergy (b:I→E)(y:S→E)(f:(S→E)→ℂ):ℝ:=
  (1/2:ℝ)*londonGlobalCoreKinetic μ b f+
    ∫q,londonLiteralCoulombPotential y q*‖f q‖^2∂londonManyMeasure μ S
def londonNuclearConstant (y:S→E):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,londonCoulombKernel (y i) (y j))
def londonGlobalFormShift (S:Type*)[Fintype S]:ℝ:=
  (Fintype.card S:ℝ)^2*((Fintype.card S:ℝ)+1)+1

lemma londonGlobalCoreMass_nonneg (f:(S→E)→ℂ):0≤londonGlobalCoreMass μ f:=
  integral_nonneg (fun _=>sq_nonneg _)
lemma londonGlobalCoreSiteKinetic_nonneg (b:I→E)(f:(S→E)→ℂ)(i:S):
    0≤londonGlobalCoreSiteKinetic μ b f i:=
  Finset.sum_nonneg (fun j _=>integral_nonneg (fun q=>sq_nonneg _))
lemma londonGlobalCoreKinetic_nonneg (b:I→E)(f:(S→E)→ℂ):
    0≤londonGlobalCoreKinetic μ b f:=
  Finset.sum_nonneg (fun i _=>londonGlobalCoreSiteKinetic_nonneg μ b f i)
lemma londonNuclearConstant_nonneg (y:S→E):0≤londonNuclearConstant y:=by
  unfold londonNuclearConstant londonCoulombKernel
  positivity

/-- Complex moving-center infinitesimal bound on the actual C1 compact
wave; no differentiability or measure-factor assumptions beyond the
physical core and its dimensional normalization. -/
theorem actual_london_complex_moving_Coulomb_infinitesimal (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:(S→E)→ℂ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(i:S)
    (c:(LondonExceptOne i→E)→E)(hc:Measurable c){a:ℝ}(ha:0<a):
    let sp:=londonSingleCoordinateSplit (X:=E) i
    let W:=fun q:S→E=>londonCoulombKernel (q i) (c (sp q).2)
    (∫q,W q*‖f q‖^2∂londonManyMeasure μ S)≤
      (a/2)*londonGlobalCoreSiteKinetic μ b f i+(1/(2*a))*londonGlobalCoreMass μ f := by
  intro sp W
  let ν:=londonManyMeasure μ S
  let r:=fun q=>(f q).re
  let z:=fun q=>(f q).im
  have hr:ContDiff ℝ 1 r:=Complex.reCLM.contDiff.comp hf
  have hz:ContDiff ℝ 1 z:=Complex.imCLM.contDiff.comp hf
  have hrS:HasCompactSupport r:=hS.comp_left (g:=Complex.re) (by simp)
  have hzS:HasCompactSupport z:=hS.comp_left (g:=Complex.im) (by simp)
  have Hr:=actual_london_moving_Coulomb_infinitesimal μ hDim b r hr hrS i c hc ha
  have Hz:=actual_london_moving_Coulomb_infinitesimal μ hDim b z hz hzS i c hc ha
  dsimp only at Hr Hz
  change (∫q,W q*(r q)^2∂ν)≤_ at Hr
  change (∫q,W q*(z q)^2∂ν)≤_ at Hz
  have hP: (∫q,W q*‖f q‖^2∂ν)=(∫q,W q*(r q)^2∂ν)+(∫q,W q*(z q)^2∂ν):=by
    simp_rw [london_complex_norm_sq_real_imag,mul_add]
    rw [integral_add (actual_london_compact_coordinate_coulomb μ hDim r hr.continuous hrS i c hc).1
      (actual_london_compact_coordinate_coulomb μ hDim z hz.continuous hzS i c hc).1]
  have hG(j:I):
      (∫q,‖fderiv ℝ f q (Pi.single i (b j))‖^2∂ν)=
      (∫q,(fderiv ℝ r q (Pi.single i (b j)))^2∂ν)+(∫q,(fderiv ℝ z q (Pi.single i (b j)))^2∂ν):=by
    have hEq(q:S→E):‖fderiv ℝ f q (Pi.single i (b j))‖^2=
        (fderiv ℝ r q (Pi.single i (b j)))^2+(fderiv ℝ z q (Pi.single i (b j)))^2:=by
      rw [london_complex_norm_sq_real_imag,(london_complex_fderiv_parts f hf q _).1,
        (london_complex_fderiv_parts f hf q _).2]
    simp_rw [hEq]
    exact integral_add (london_many_real_directional_memLp μ r hr hrS i (b j)).integrable_sq
      (london_many_real_directional_memLp μ z hz hzS i (b j)).integrable_sq
  have hM:londonGlobalCoreMass μ f=(∫q,r q^2∂ν)+(∫q,z q^2∂ν):=by
    unfold londonGlobalCoreMass
    simp_rw [london_complex_norm_sq_real_imag]
    exact integral_add (hr.continuous.memLp_of_hasCompactSupport hrS : MemLp r 2 ν).integrable_sq
      (hz.continuous.memLp_of_hasCompactSupport hzS : MemLp z 2 ν).integrable_sq
  have hK:londonGlobalCoreSiteKinetic μ b f i=
      (∑j:I,∫q,(fderiv ℝ r q (Pi.single i (b j)))^2∂ν)+
      (∑j:I,∫q,(fderiv ℝ z q (Pi.single i (b j)))^2∂ν):=by
    unfold londonGlobalCoreSiteKinetic
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _=>hG j)
  rw [hP,hM,hK]
  linarith only [Hr,Hz]

lemma london_nuclear_term_bound (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:(S→E)→ℂ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(y:S→E)(i j:S)
    {a:ℝ}(ha:0<a):
    (∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2∂londonManyMeasure μ S)≤
      (a/2)*londonGlobalCoreSiteKinetic μ b f j+(1/(2*a))*londonGlobalCoreMass μ f := by
  simp_rw [london_literal_coulomb_swap (y i)]
  exact actual_london_complex_moving_Coulomb_infinitesimal μ hDim b f hf hS j (fun _=>y i) measurable_const ha

lemma london_pair_term_bound (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:(S→E)→ℂ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(i j:S)
    {a:ℝ}(ha:0<a):
    (∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2∂londonManyMeasure μ S)≤
      (a/2)*londonGlobalCoreSiteKinetic μ b f i+(1/(2*a))*londonGlobalCoreMass μ f := by
  by_cases hij:j=i
  · subst j
    have hh:(∫q:S→E,londonCoulombKernel (q i) (q i)*‖f q‖^2∂londonManyMeasure μ S)=0:=by
      simp [londonCoulombKernel]
    rw [hh]
    exact add_nonneg (mul_nonneg (by positivity) (londonGlobalCoreSiteKinetic_nonneg μ b f i))
      (mul_nonneg (by positivity) (londonGlobalCoreMass_nonneg μ f))
  · have H:=actual_london_complex_moving_Coulomb_infinitesimal μ hDim b f hf hS i
      (fun z=>z ⟨j,hij⟩) (measurable_pi_apply _) ha
    simpa only [london_single_coordinate_split_apply] using H

/-- Exact finite many-body Coulomb sums obey infinitesimal control,
with constants depending only on the finite particle count. -/
theorem london_core_Coulomb_sums_bound (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f:(S→E)→ℂ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f)(y:S→E)
    {a:ℝ}(ha:0<a):
    let ν:=londonManyMeasure μ S
    let N:ℝ:=Fintype.card S
    (∑i:S,∑j:S,∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2∂ν)≤
      N*(a/2)*londonGlobalCoreKinetic μ b f+N^2/(2*a)*londonGlobalCoreMass μ f ∧
    (∑i:S,∑j:S,∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2∂ν)≤
      N*(a/2)*londonGlobalCoreKinetic μ b f+N^2/(2*a)*londonGlobalCoreMass μ f := by
  intro ν N
  let K:=fun i:S=>londonGlobalCoreSiteKinetic μ b f i
  let M:=londonGlobalCoreMass μ f
  constructor
  · have H:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset S))=>
        Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset S))=>
          london_nuclear_term_bound μ hDim b f hf hS y i j ha))
    change (∑i:S,∑j:S,∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2∂ν)≤
      (∑i:S,∑j:S,((a/2)*K j+(1/(2*a))*M)) at H
    refine H.trans_eq ?_
    change (∑i:S,∑j:S,((a/2)*K j+(1/(2*a))*M))=
      N*(a/2)*(∑i:S,K i)+N^2/(2*a)*M
    have hInner:(∑j:S,((a/2)*K j+(1/(2*a))*M))=(a/2)*(∑j:S,K j)+N*((1/(2*a))*M):=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp_rw [hInner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold N;ring
  · have H:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset S))=>
        Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset S))=>
          london_pair_term_bound μ hDim b f hf hS i j ha))
    change (∑i:S,∑j:S,∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2∂ν)≤
      (∑i:S,∑j:S,((a/2)*K i+(1/(2*a))*M)) at H
    refine H.trans_eq ?_
    change (∑i:S,∑j:S,((a/2)*K i+(1/(2*a))*M))=
      N*(a/2)*(∑i:S,K i)+N^2/(2*a)*M
    have hInner(i:S):(∑j:S,((a/2)*K i+(1/(2*a))*M))=
        (N*(a/2))*K i+N*((1/(2*a))*M):=by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];unfold N;ring
    simp_rw [hInner]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold N;ring

/-- The literal complex neutral Coulomb energy, shifted by an explicit
finite constant, has a genuine H1-equivalent positive form norm.
This is the operative semiboundedness/closed-form estimate for
the many-body Schrödinger Hamiltonian. -/
theorem actual_london_global_core_shifted_coercivity (hDim:finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:S→E)(f:(S→E)→ℂ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    let N:ℝ:=Fintype.card S
    let M:=londonGlobalCoreMass μ f
    let K:=londonGlobalCoreKinetic μ b f
    let Q:=londonGlobalCoreEnergy μ b y f+londonGlobalFormShift S*M
    (1/4:ℝ)*K+M≤Q ∧
    Q≤(1+N+londonGlobalFormShift S+londonNuclearConstant y+N^2)*(K+M) := by
  intro N M K Q
  let ν:=londonManyMeasure μ S
  let n:=∑i:S,∑j:S,∫q,londonCoulombKernel (y i) (q j)*‖f q‖^2∂ν
  let p:=∑i:S,∑j:S,∫q,londonCoulombKernel (q i) (q j)*‖f q‖^2∂ν
  have H:=actual_london_complex_coulomb_integrable μ hDim f hf.continuous hS y (fun _:S=>0)
  have hSplit:=london_full_Coulomb_integral_split μ y f
    (hf.continuous.memLp_of_hasCompactSupport hS : MemLp f 2 ν).norm.integrable_sq
    (fun i j=>by simpa only [zero_add] using H.1 i j)
    (fun i j=>by simpa only [zero_add] using H.2.1 i j)
  have hQ:Q=K/2-n+londonNuclearConstant y*M+p/2+londonGlobalFormShift S*M := by
    unfold Q londonGlobalCoreEnergy
    rw [hSplit.2]
    change (1/2:ℝ)*K+(-n+londonNuclearConstant y*M+(1/2:ℝ)*p)+londonGlobalFormShift S*M=_
    ring
  have hN:0≤N:=Nat.cast_nonneg _
  have hM:0≤M:=londonGlobalCoreMass_nonneg μ f
  have hK:0≤K:=londonGlobalCoreKinetic_nonneg μ b f
  have hNN:0≤n:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>integral_nonneg (fun q=>by unfold londonCoulombKernel;positivity)))
  have hPP:0≤p:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>integral_nonneg (fun q=>by unfold londonCoulombKernel;positivity)))
  have hC:0≤londonNuclearConstant y:=londonNuclearConstant_nonneg y
  let a:ℝ:=1/(2*(N+1))
  have ha:0<a:=by unfold a;positivity
  have hLo: n≤N*(a/2)*K+N^2/(2*a)*M:=(london_core_Coulomb_sums_bound μ hDim b f hf hS y ha).1
  have hNK:N*(a/2)≤(1/4:ℝ):=by
    unfold a
    have hn:0<N+1:=by positivity
    field_simp [hn.ne']
    nlinarith only [hN]
  have hNM:N^2/(2*a)=N^2*(N+1):=by
    unfold a;field_simp [show N+1≠0 by positivity] <;> ring
  have hA:=mul_le_mul_of_nonneg_right hNK hK
  rw [hNM] at hLo
  have hP:p≤N/2*K+N^2/2*M:=by
    have HH:=(london_core_Coulomb_sums_bound μ hDim b f hf hS y (a:=1) zero_lt_one).2
    change p≤N*(1/2)*K+N^2/(2*1)*M at HH
    norm_num at HH
    convert HH using 1 <;> ring
  have hshift:londonGlobalFormShift S=N^2*(N+1)+1:=rfl
  have hshift0:0≤londonGlobalFormShift S:=by rw [hshift];positivity
  refine ⟨?_,?_⟩
  · rw [hQ,hshift]
    nlinarith only [hLo,hA,hPP,mul_nonneg hC hM]
  · rw [hQ]
    nlinarith only [hNN,hP,hN,hM,hK,mul_nonneg hN hK,mul_nonneg hN hM,
      mul_nonneg hC hK,mul_nonneg hshift0 hK,mul_nonneg (sq_nonneg N) hK,mul_nonneg (sq_nonneg N) hM]

#print axioms actual_london_complex_moving_Coulomb_infinitesimal
#print axioms london_core_Coulomb_sums_bound
#print axioms actual_london_global_core_shifted_coercivity
end
end LondonLower
