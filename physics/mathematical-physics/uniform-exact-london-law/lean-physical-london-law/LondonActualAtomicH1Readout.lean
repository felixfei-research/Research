import LondonActualAtomicFullGap
import LondonActualOddFriedrichsInverse
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 14000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_atomic_radial_multiplier_memLp (u:Lp ℝ 2 μ):
    MemLp (fun x:E=>u x•londonGroundRadial x) 2 μ:=by
  have hM:Measurable (londonGroundRadial:E→E):=continuous_norm.measurable.inv.smul measurable_id
  apply (Lp.memLp u).mono ((Lp.memLp u).1.smul hM.aestronglyMeasurable)
  filter_upwards [] with x
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le x)

def londonAtomicRadialL2 (u:Lp ℝ 2 μ):Lp E 2 μ:=
  (london_atomic_radial_multiplier_memLp μ u).toLp _

lemma london_atomic_radial_norm_bound (u:Lp ℝ 2 μ):‖londonAtomicRadialL2 μ u‖≤‖u‖:=by
  rw [londonAtomicRadialL2,Lp.norm_toLp,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).2.ne
  apply eLpNorm_mono_ae
  filter_upwards [] with x
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le x)

def londonAtomicRadialLinear:Lp ℝ 2 μ→ₗ[ℝ] Lp E 2 μ where
  toFun:=londonAtomicRadialL2 μ
  map_add':=by
    intro u v
    apply Lp.ext
    unfold londonAtomicRadialL2
    filter_upwards [(london_atomic_radial_multiplier_memLp μ (u+v)).coeFn_toLp,
       (london_atomic_radial_multiplier_memLp μ u).coeFn_toLp,
       (london_atomic_radial_multiplier_memLp μ v).coeFn_toLp,
       Lp.coeFn_add u v, Lp.coeFn_add ((london_atomic_radial_multiplier_memLp μ u).toLp _) ((london_atomic_radial_multiplier_memLp μ v).toLp _)] with x h1 h2 h3 h4 h5
    simp only [h1,h2,h3,h4,h5,Pi.add_apply,add_smul]
  map_smul':=by
    intro a u
    apply Lp.ext
    unfold londonAtomicRadialL2
    filter_upwards [(london_atomic_radial_multiplier_memLp μ (a•u)).coeFn_toLp,(london_atomic_radial_multiplier_memLp μ u).coeFn_toLp,
       Lp.coeFn_smul a u,Lp.coeFn_smul a ((london_atomic_radial_multiplier_memLp μ u).toLp _)] with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h4,Pi.smul_apply,h2,h3,Pi.smul_apply,smul_smul]
    rfl

def londonAtomicRadialCLM:Lp ℝ 2 μ→L[ℝ] Lp E 2 μ:=
  (londonAtomicRadialLinear μ).mkContinuous 1 (fun u=>by simpa using london_atomic_radial_norm_bound μ u)

abbrev LondonAtomicH1Graph (μ:Measure E):=Lp ℝ 2 μ × Lp E 2 μ

def londonAtomicCovCLM:LondonAtomicH1Graph μ→L[ℝ] Lp E 2 μ:=
  ContinuousLinearMap.snd ℝ (Lp ℝ 2 μ) (Lp E 2 μ)+(londonAtomicRadialCLM μ).comp (ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp E 2 μ))

def londonAtomicGraphEnergy (u:LondonAtomicH1Graph μ):ℝ:=‖londonAtomicCovCLM μ u‖^2/2

lemma london_atomic_graph_energy_apply (u:LondonAtomicH1Graph μ):
    londonAtomicGraphEnergy μ u=‖u.2+londonAtomicRadialL2 μ u.1‖^2/2:=rfl

lemma london_atomic_grad_memLp (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    MemLp (londonAtomicGradient f) 2 μ:=by
  have H:=((hf.continuous_fderiv le_rfl).memLp_of_hasCompactSupport (hS.fderiv ℝ) :MemLp (fderiv ℝ f) 2 μ)
  have hC:Continuous (londonAtomicGradient f):=(london_atomic_gradient_actual f hf).1
  have hZ:HasCompactSupport (londonAtomicGradient f):=HasCompactSupport.comp_left (g:=(InnerProductSpace.toDual ℝ E).symm) (hS.fderiv ℝ) (by simp)
  exact hC.memLp_of_hasCompactSupport hZ

def londonAtomicLiteralGraph (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):LondonAtomicH1Graph μ:=
  ((hf.continuous.memLp_of_hasCompactSupport hS).toLp f,(london_atomic_grad_memLp μ f hf hS).toLp _)

def londonAtomicCoreSet:Set (LondonAtomicH1Graph μ):=
  {u | ∃(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f),u=londonAtomicLiteralGraph μ f hf hS}

def londonAtomicClosedH1Set:Set (LondonAtomicH1Graph μ):=closure (londonAtomicCoreSet μ)

lemma london_atomic_core_in_closed (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    londonAtomicLiteralGraph μ f hf hS∈londonAtomicClosedH1Set μ:=subset_closure ⟨f,hf,hS,rfl⟩

lemma london_atomic_compact_radius (f:E→ℝ)(hS:HasCompactSupport f):
    ∃R:ℝ,0<R ∧ ∀x:E,R≤‖x‖→f x=0:=by
  obtain ⟨C,hC⟩:=hS.isBounded.exists_norm_le
  refine ⟨max 1 (C+1),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x hx
  by_contra H
  have hxS:x∈tsupport f:=subset_closure H
  linarith only [hC x hxS,hx,le_max_right (1:ℝ) (C+1)]

lemma london_atomic_l2_norm_sq {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f:E→F)(hF:MemLp f 2 μ):
    ‖hF.toLp f‖^2=(∫x:E,‖f x‖^2 ∂μ):=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

lemma london_atomic_literal_energy (hDim:Module.finrank ℝ E=3)
    {I:Type*} [Fintype I] [DecidableEq I](b:OrthonormalBasis I ℝ E)
    (f:E→ℝ)(hf:ContDiff ℝ 1 f)(hS:HasCompactSupport f):
    londonAtomicGraphEnergy μ (londonAtomicLiteralGraph μ f hf hS)=londonAtomicForm μ b f:=by
  let p:=londonAtomicLiteralGraph μ f hf hS
  let V:=londonAtomicGradient f
  have hF:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hS
  have hV:MemLp V 2 μ:=london_atomic_grad_memLp μ f hf hS
  have hR:MemLp (fun x:E=>f x•londonGroundRadial x) 2 μ:=by
    have hM:Measurable (londonGroundRadial:E→E):=continuous_norm.measurable.inv.smul measurable_id
    apply hF.mono (hF.1.smul hM.aestronglyMeasurable)
    filter_upwards [] with x
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (london_ground_radial_norm_le x)
  have hRd:londonAtomicRadialL2 μ p.1=hR.toLp _:=by
    unfold londonAtomicRadialL2 p londonAtomicLiteralGraph
    apply MemLp.toLp_congr
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  have hCov:londonAtomicCovCLM μ p=(hV.add hR).toLp (fun x:E=>V x+f x•londonGroundRadial x):=by
    change p.2+londonAtomicRadialL2 μ p.1=_
    rw [hRd]
    exact (MemLp.toLp_add hV hR).symm
  obtain ⟨R,hR0,hSupp⟩:=london_atomic_compact_radius f hS
  have H:=actual_london_ground_exact_square μ hDim b f hf hR0 hSupp
  unfold londonAtomicGraphEnergy
  change ‖londonAtomicCovCLM μ p‖^2/2=_
  rw [hCov,london_atomic_l2_norm_sq μ]
  change (∫x:E,‖V x+f x•londonGroundRadial x‖^2 ∂μ)/2=_
  linarith only [H]

#print axioms london_atomic_radial_norm_bound
#print axioms london_atomic_literal_energy
end
end LondonLower
