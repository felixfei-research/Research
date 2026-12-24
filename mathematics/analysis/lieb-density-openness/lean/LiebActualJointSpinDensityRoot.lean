import LiebActualJointTubeStrong

/-! Actual normalized spin-summed density square-root, represented by
a supported root graph. Any such graph with the prescribed nonnegative
a.e. value is jointly strong in every Cartesian derivative. -/
set_option maxHeartbeats 1700000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "V" => ActualSpinFibre N s K

def actualSpinDensityRootValue (v : X→V) (x:E) := Real.sqrt (actualSpinPhysicalDensity v x)

theorem actual_spin_density_root_value_scaled (v : X→V) (x:E) :
    actualSpinDensityRootValue v x=Real.sqrt ((N+1:ℕ):ℝ)*actualPhysicalHeadRoot v x := by
  unfold actualSpinDensityRootValue actualSpinPhysicalDensity actualPhysicalHeadRoot
  exact Real.sqrt_mul (by positivity) _

theorem actual_spin_density_root_value_square (v : X→V) (x:E) :
    (actualSpinDensityRootValue v x)^2=actualSpinPhysicalDensity v x :=
  Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _))

theorem actual_spin_density_nonnegative_root_graph (Ω : Set E) (F : ActualPhysicalConfigApprox N d V)
    (hF : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F) :
    ∃ A : ActualPhysicalRootApprox d,ActualRootDirichletSupported Ω A ∧
      A.f=ᵐ[volume] actualSpinDensityRootValue F.value := by
  obtain ⟨R,hR,hRf,_⟩ := actual_physical_head_root_graph Ω F hF
  let a := Real.sqrt ((N+1:ℕ):ℝ)
  refine ⟨actualScaledPhysicalRoot R a,actual_scaled_root_supported Ω R a hR,?_⟩
  filter_upwards [hRf] with x hx
  rw [(actual_scaled_root_formula R a).1,actual_spin_density_root_value_scaled]
  simp only [hx,a]

theorem actual_spin_density_root_any_choice_joint (Ω : Set E)
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (F n))
    (hF0dom : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F0)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ j,Tendsto (fun n=>∫ x,‖(F n).jet (0,j) x-F0.jet (0,j) x‖^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAf : ∀ n,(A n).f=ᵐ[volume] actualSpinDensityRootValue (F n).value)
    (hA0f : A0.f=ᵐ[volume] actualSpinDensityRootValue F0.value) :
    Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0) := by
  choose R hR hRf hRj using fun n=>actual_physical_head_root_graph Ω (F n) (hFdom n)
  obtain ⟨R0,hR0,hR0f,hR0j⟩ := actual_physical_head_root_graph Ω F0 hF0dom
  obtain ⟨hS,hD⟩ := actual_physical_head_root_any_choice_joint Ω F F0 hFdom hF0dom hF hJ R R0 hRf hR0f
  let a := Real.sqrt ((N+1:ℕ):ℝ)
  let G n := actualScaledPhysicalRoot (R n) a
  let G0 := actualScaledPhysicalRoot R0 a
  have hE n : (A n).f=ᵐ[volume] (G n).f := by
    filter_upwards [hAf n,hRf n] with x hx hy
    rw [hx,(actual_scaled_root_formula (R n) a).1,actual_spin_density_root_value_scaled]
    simp only [hy,a]
  have hE0 : A0.f=ᵐ[volume] G0.f := by
    filter_upwards [hA0f,hR0f] with x hx hy
    rw [hx,(actual_scaled_root_formula R0 a).1,actual_spin_density_root_value_scaled]
    simp only [hy,a]
  have hSD : Tendsto (fun n=>a^2*(∫ x,((R n).f x-R0.f x)^2)) atTop (𝓝 0) := by simpa only [mul_zero] using hS.const_mul (a^2)
  have hDD j : Tendsto (fun n=>a^2*(∫ x,((R n).df j x-R0.df j x)^2)) atTop (𝓝 0) := by simpa only [mul_zero] using (hD j).const_mul (a^2)
  refine ⟨?_,?_⟩
  · apply hSD.congr'
    filter_upwards [] with n
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hE n,hE0] with x hx hy
    rw [hx,hy]
    simp only [G,G0,(actual_scaled_root_formula _ _).1]
    ring
  · intro j
    apply (hDD j).congr'
    filter_upwards [] with n
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hE n,hE0,actual_root_equality_jet_locality (A n) (G n) j,
      actual_root_equality_jet_locality A0 G0 j] with x hx hy hxy hy0
    rw [hxy hx,hy0 hy]
    simp only [G,G0,(actual_scaled_root_formula _ _).2]
    ring

#print axioms actual_spin_density_root_value_scaled
#print axioms actual_spin_density_root_value_square
#print axioms actual_spin_density_nonnegative_root_graph
#print axioms actual_spin_density_root_any_choice_joint
end LiebFiniteSpinSewing
