import LondonActualGlobalCommonH1Approx
import LondonActualFermionSpinIntertwiner
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]
variable {K:Type*}[Fintype K]

def londonSmoothSpinWave (α φ:X→ℝ)(Ψ:X→K→ℂ)(x:X)(σ:K):ℂ:=
  ∫y:X,(φ (x-y)*α y)•Ψ y σ ∂ν

def londonSpinMatrixAction (A:K→K→ℂ)(ψ:K→ℂ)(σ:K):ℂ:=
  ∑t:K,A σ t*ψ t

lemma london_smooth_spin_weight_L2 (α φ:X→ℝ)(hα:Continuous α)(hφ:Continuous φ)(hφS:HasCompactSupport φ)(x:X):
    MemLp (fun y=>φ (x-y)*α y) 2 ν:=by
  let e:X≃ₜ X:=(Homeomorph.neg X).trans (Homeomorph.addLeft x)
  have he:⇑e=(fun y:X=>x-y):=by funext y;simp [e,sub_eq_add_neg]
  have hS:HasCompactSupport (fun y=>φ (x-y)):=by
    change HasCompactSupport (φ ∘ (fun y=>x-y))
    rw [←he];exact hφS.comp_homeomorph e
  exact ((hφ.comp (continuous_const.sub continuous_id)).mul hα).memLp_of_hasCompactSupport hS.mul_right

lemma london_smooth_spin_integrable (α φ:X→ℝ)(Ψ:X→K→ℂ)
    (hα:Continuous α)(hφ:Continuous φ)(hφS:HasCompactSupport φ)(hΨ:∀σ,MemLp (fun y=>Ψ y σ) 2 ν)(x:X)(σ:K):
    Integrable (fun y:X=>(φ (x-y)*α y)•Ψ y σ) ν:=by
  have h:=((hΨ σ).smul (london_smooth_spin_weight_L2 ν α φ hα hφ hφS x):MemLp _ 1 ν)
  exact (memLp_one_iff_integrable.mp h)

lemma london_smooth_spin_value_reim (α φ:X→ℝ)(Ψ:X→K→ℂ)
    (hα:Continuous α)(hφ:Continuous φ)(hφS:HasCompactSupport φ)(hΨ:∀σ,MemLp (fun y=>Ψ y σ) 2 ν)(x:X)(σ:K):
    (londonSmoothSpinWave ν α φ Ψ x σ).re=londonScalarConvolution ν (fun y=>α y*(Ψ y σ).re) φ x ∧
    (londonSmoothSpinWave ν α φ Ψ x σ).im=londonScalarConvolution ν (fun y=>α y*(Ψ y σ).im) φ x:=by
  have hI:=london_smooth_spin_integrable ν α φ Ψ hα hφ hφS hΨ x σ
  have hR:=Complex.reCLM.integral_comp_comm hI
  have hM:=Complex.imCLM.integral_comp_comm hI
  refine ⟨?_,?_⟩
  · -- Explicit real-component integral.
    change Complex.reCLM (∫y:X,(φ (x-y)*α y)•Ψ y σ ∂ν)=_
    rw [←hR]
    unfold londonScalarConvolution
    apply integral_congr_ae
    exact Eventually.of_forall (fun y=>by change ((φ (x-y)*α y)•Ψ y σ).re=(α y*(Ψ y σ).re)*φ (x-y);rw [Complex.smul_re,smul_eq_mul];ring)
  · change Complex.imCLM (∫y:X,(φ (x-y)*α y)•Ψ y σ ∂ν)=_
    rw [←hM]
    unfold londonScalarConvolution
    apply integral_congr_ae
    exact Eventually.of_forall (fun y=>by change ((φ (x-y)*α y)•Ψ y σ).im=(α y*(Ψ y σ).im)*φ (x-y);rw [Complex.smul_im,smul_eq_mul];ring)

/-- Any constant homogeneous spin matrix relation, including a total
spin eigenspace relation, is exactly preserved by common spatial
cutoff and smoothing. The input relation may hold only a.e. -/
theorem actual_london_smoothing_preserves_spin_eigen (α φ:X→ℝ)(Ψ:X→K→ℂ)
    (hα:Continuous α)(hφ:Continuous φ)(hφS:HasCompactSupport φ)(hΨ:∀σ,MemLp (fun y=>Ψ y σ) 2 ν)
    (A:K→K→ℂ)(c:ℂ)(hEigen:∀σ:K,∀ᵐy:X ∂ν,londonSpinMatrixAction A (Ψ y) σ=c*Ψ y σ)(x:X)(σ:K):
    londonSpinMatrixAction A (londonSmoothSpinWave ν α φ Ψ x) σ=c*londonSmoothSpinWave ν α φ Ψ x σ:=by
  let B:=fun y:X=>φ (x-y)*α y
  let H:=fun t:K=>fun y:X=>B y•Ψ y t
  have hI(t:K):Integrable (H t) ν:=london_smooth_spin_integrable ν α φ Ψ hα hφ hφS hΨ x t
  unfold londonSpinMatrixAction londonSmoothSpinWave
  change (∑t:K,A σ t*(∫y,H t y ∂ν))=c*(∫y,H σ y ∂ν)
  simp_rw [←integral_const_mul]
  rw [←integral_finset_sum _ (fun t _=>(hI t).const_mul (A σ t))]
  apply integral_congr_ae
  filter_upwards [hEigen σ] with y hy
  change ∑t:K,A σ t*H t y=c*H σ y
  simp only [H,Complex.real_smul]
  calc
    _=(B y:ℂ)*∑t:K,A σ t*Ψ y t:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro t _;ring
    _=(B y:ℂ)*(c*Ψ y σ):=by exact congrArg (fun z:ℂ=>(B y:ℂ)*z) hy
    _=_:=by ring

variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
variable (μ:Measure E)[IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

def londonSpatialPerm (π:Equiv.Perm S)(q:S→E):S→E:=fun i=>q (π i)

lemma london_spatial_perm_equiv (π:Equiv.Perm S):
    ⇑(londonAssignedEquiv (fun _:S=>(0:E)) π)=londonSpatialPerm (E:=E) π:=by
  funext q i
  rw [london_assigned_equiv_apply]
  simp [londonAssignedCoordinates,londonSpatialPerm]

lemma london_product_permutation (p:E→ℝ)(π:Equiv.Perm S)(q:S→E):
    londonManyProductWave (fun _:S=>p) (londonSpatialPerm π q)=londonManyProductWave (fun _:S=>p) q:=by
  unfold londonManyProductWave londonSpatialPerm
  exact Equiv.prod_comp π (fun i=>p (q i))

/-- A genuine common cutoff and product mollifier convert an a.e.
simultaneous spatial-spin antisymmetry into exact pointwise
antisymmetry on the smooth approximants. -/
theorem actual_london_smoothing_preserves_fermion
    (α φ:(S→E)→ℝ)(Ψ:(S→E)→(S→Fin 2)→ℂ)
    (hα:Continuous α)(hφ:Continuous φ)(hφS:HasCompactSupport φ)
    (hΨ:∀σ,MemLp (fun y=>Ψ y σ) 2 (londonManyMeasure μ S))
    (π:Equiv.Perm S)(hαπ:∀y,α (londonSpatialPerm π y)=α y)
    (hφπ:∀y,φ (londonSpatialPerm π y)=φ y)
    (hAnti:∀σ:S→Fin 2,∀ᵐy:S→E ∂londonManyMeasure μ S,
        Ψ (londonSpatialPerm π y) (fun i=>σ (π i))= -Ψ y σ)
    (x:S→E)(σ:S→Fin 2):
    londonSmoothSpinWave (londonManyMeasure μ S) α φ Ψ (londonSpatialPerm π x) (fun i=>σ (π i))=
      -londonSmoothSpinWave (londonManyMeasure μ S) α φ Ψ x σ:=by
  let ν:=londonManyMeasure μ S
  let e:=londonAssignedEquiv (fun _:S=>(0:E)) π
  have he:⇑e=londonSpatialPerm π:=london_spatial_perm_equiv π
  have hP:MeasurePreserving e ν ν:=london_assigned_preserving μ _ π
  let B:=fun y:S→E=>(φ (londonSpatialPerm π x-y)*α y)•Ψ y (fun i=>σ (π i))
  change (∫y,B y ∂ν)=-(∫y,(φ (x-y)*α y)•Ψ y σ ∂ν)
  rw [←hP.integral_comp' B,←integral_neg]
  apply integral_congr_ae
  filter_upwards [hAnti σ] with y hy
  rw [he]
  unfold B
  have H:londonSpatialPerm π x-londonSpatialPerm π y=londonSpatialPerm π (x-y):=rfl
  rw [H,hφπ,hαπ,hy,smul_neg]

#print axioms actual_london_smoothing_preserves_spin_eigen
#print axioms actual_london_smoothing_preserves_fermion
end
end LondonLower
