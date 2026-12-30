import IwaniecActualSchwartzFourierIsometry
import IwaniecActualSmoothLpApprox
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped SchwartzMap FourierTransform ENNReal
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι
local notation "H" => Lp E 2 (volume : Measure V)
local notation "S" => 𝓢(V,E)

theorem actual_L2_Fourier_equiv_exists :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ f : S, U (f.toLp 2 volume)=(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume := by
  let a : S→ₗ[ℂ]H := (SchwartzMap.toLpCLM ℂ E 2 (volume : Measure V)).toLinearMap
  let D := LinearMap.range a
  have ha : Function.Injective a := SchwartzMap.injective_toLp 2 volume
  let e : S ≃ₗ[ℂ] D := LinearEquiv.ofInjective a ha
  have hDense : DenseRange (D.subtypeL : D→H) := by
    have h : DenseRange (fun f : S=>f.toLp 2 (volume : Measure V)) := actual_schwartz_dense_Lp 2 (by simp)
    have he : Set.range (D.subtypeL : D→H)=Set.range a := by
      ext x
      simp [D]
    simpa only [DenseRange,he] using h
  let F : S→L[ℂ]S := SchwartzMap.fourierTransformCLM ℂ
  let A : D→ₗ[ℂ]H := a.comp (F.toLinearMap.comp e.symm.toLinearMap)
  have hA (x : D) : ‖A x‖=‖x‖ := by
    let f := e.symm x
    have hax : a f=(x:H) := congrArg Subtype.val (e.apply_symm_apply x)
    change ‖(F f).toLp 2 volume‖=‖(x:H)‖
    rw [actual_schwartz_fourier_L2_norm]
    exact congrArg norm hax
  let L := A.mkContinuous 1 (fun x=>by rw [hA,one_mul])
  have hiso : Isometry (D.subtypeL : D→H) := fun x y=>rfl
  let T := L.extend D.subtypeL hDense hiso.isUniformInducing
  have hT (x : D) : T x=A x := L.extend_eq D.subtypeL hDense hiso.isUniformInducing x
  have hTNorm (x : H) : ‖T x‖=‖x‖ := by
    apply hDense.induction_on (p:=fun z=>‖T z‖=‖z‖) x (isClosed_eq T.continuous.norm continuous_norm)
    intro y
    change ‖T y‖=‖(y:H)‖
    rw [hT,hA]; rfl
  have hApply (f : S) : T (f.toLp 2 volume)=(F f).toLp 2 volume := by
    change T ((e f:D):H)= _
    rw [hT]
    change a (F (e.symm (e f)))= _
    rw [e.symm_apply_apply]
    rfl
  let I : H→ₗᵢ[ℂ]H := { T.toLinearMap with norm_map' := hTNorm }
  have hIclosed : IsClosed (Set.range I) := I.isometry.isUniformInducing.isComplete_range.isClosed
  have hIr : DenseRange I := by
    intro x
    have hd : DenseRange (fun f : S=>f.toLp 2 (volume : Measure V)) := actual_schwartz_dense_Lp 2 (by simp)
    have hx := hd x
    apply closure_mono _ hx
    rintro y ⟨g,rfl⟩
    let f := (SchwartzMap.fourierTransformCLE ℂ).symm g
    refine ⟨f.toLp 2 volume,?_⟩
    change T (f.toLp 2 volume)=g.toLp 2 volume
    rw [hApply]
    exact congrArg (fun q : S=>q.toLp 2 volume) ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply g)
  have hIsurj : Function.Surjective I := fun x=>by simpa only [hIclosed.closure_eq] using hIr x
  exact ⟨LinearIsometryEquiv.ofSurjective I hIsurj, hApply⟩

def actualL2Fourier : H ≃ₗᵢ[ℂ] H := Classical.choose actual_L2_Fourier_equiv_exists

theorem actual_L2Fourier_schwartz (f : S) : actualL2Fourier (f.toLp 2 volume)=(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume :=
  Classical.choose_spec actual_L2_Fourier_equiv_exists f

#print axioms IwaniecMartin.actual_L2_Fourier_equiv_exists
#print axioms IwaniecMartin.actualL2Fourier
#print axioms IwaniecMartin.actual_L2Fourier_schwartz
end IwaniecMartin
