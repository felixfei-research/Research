import IwaniecActualCircleKernelMass
import Mathlib.MeasureTheory.Integral.Pi

/-! Concrete normalized product probability kernel on the actual Haar
torus: C¹ directional jets, exact normalization, evenness, and
scale-independent t-scaled L¹ jet cost. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d

theorem actual_circle_kernel_nonneg (t : ℝ) (ht : 0<t) (ht2 : t<1/2) (q : UnitAddCircle) :
    0≤actualCircleKernel t ht ht2 q :=
  mul_nonneg (inv_nonneg.mpr (mul_pos ht actual_bump_mass_pos).le) (actual_circle_bump_nonneg t ht ht2 q)

theorem actual_circle_kernel_even (t : ℝ) (ht : 0<t) (ht2 : t<1/2) (q : UnitAddCircle) :
    actualCircleKernel t ht ht2 (-q)=actualCircleKernel t ht ht2 q := by
  change (t*actualBumpMass)⁻¹*actualCircleBump t ht ht2 (-q)=_
  rw [actual_circle_bump_even]
  rfl

theorem actual_circle_kernel_derivative (t : ℝ) (ht : 0<t) (ht2 : t<1/2) (x : ℝ) :
    HasDerivAt (fun s : ℝ=>actualCircleKernel t ht ht2 ((x+s:ℝ):UnitAddCircle))
      (actualCircleKernelJet t ht ht2 (x:UnitAddCircle)) 0 :=
  (actual_circle_bump_derivative t ht ht2 x).const_mul ((t*actualBumpMass)⁻¹)

def actualProductKernel (t : ℝ) (ht : 0<t) (ht2 : t<1/2) : ActualTorusC1Test d ℝ where
  value := ⟨fun q=>∏ j,actualCircleKernel t ht ht2 (q j),
    continuous_finset_prod _ (fun j _=>(actualCircleKernel t ht ht2).continuous.comp (continuous_apply j))⟩
  jet j := ⟨fun q=>actualCircleKernelJet t ht ht2 (q j)*
      ∏ i∈Finset.univ.erase j,actualCircleKernel t ht ht2 (q i),
    ((actualCircleKernelJet t ht ht2).continuous.comp (continuous_apply j)).mul
      (continuous_finset_prod _ (fun i _=>(actualCircleKernel t ht ht2).continuous.comp (continuous_apply i)))⟩
  derivative x j := by
    let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
    let C := ∏ i∈Finset.univ.erase j,actualCircleKernel t ht ht2 (x i:UnitAddCircle)
    have hEq (s : ℝ) : (∏ i,actualCircleKernel t ht ht2 (actualTorusFold (x+s • e) i)) =
        actualCircleKernel t ht ht2 ((x j+s:ℝ):UnitAddCircle)*C := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [actualTorusFold,e]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne := (Finset.mem_erase.mp hi).1
        simp [actualTorusFold,e,Pi.single_eq_of_ne hne]
    have h := (actual_circle_kernel_derivative t ht ht2 (x j)).mul_const C
    convert h using 1
    · funext s
      exact hEq s

theorem actual_product_kernel_nonnegative (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (q : ActualTorus d) : 0≤(actualProductKernel t ht ht2).value q := by
  change 0≤∏ j,actualCircleKernel t ht ht2 (q j)
  exact Finset.prod_nonneg (fun j _=>actual_circle_kernel_nonneg t ht ht2 (q j))

theorem actual_product_kernel_even (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (q : ActualTorus d) : (actualProductKernel t ht ht2).value (-q)=(actualProductKernel t ht ht2).value q := by
  change (∏ j,actualCircleKernel t ht ht2 (-q j))=_
  simp_rw [actual_circle_kernel_even]
  rfl

theorem actual_product_kernel_mass (t : ℝ) (ht : 0<t) (ht2 : t<1/2) :
    (∫ q,(actualProductKernel t ht ht2).value q ∂μ)=1 := by
  unfold actualTorusHaar
  change (∫ q,∏ j,actualCircleKernel t ht ht2 (q j) ∂(Measure.pi (fun _ : d=>(volume:Measure UnitAddCircle))))=1
  rw [integral_fintype_prod_eq_prod]
  simp_rw [actual_circle_kernel_mass,Finset.prod_const_one]

theorem actual_product_kernel_jet_cost (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (j : d) : t*(∫ q,|(actualProductKernel t ht ht2).jet j q| ∂μ)=actualBumpJetCost/actualBumpMass := by
  let K (i : d) (q : UnitAddCircle) : ℝ :=
    if i=j then |actualCircleKernelJet t ht ht2 q| else actualCircleKernel t ht ht2 q
  have he (q : ActualTorus d) : |(actualProductKernel t ht ht2).jet j q|=∏ i,K i (q i) := by
    change |actualCircleKernelJet t ht ht2 (q j)*
      ∏ i∈Finset.univ.erase j,actualCircleKernel t ht ht2 (q i)|=_
    rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun i _=>actual_circle_kernel_nonneg _ _ _ _)),
      ←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp [K]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [K,(Finset.mem_erase.mp hi).1]
  simp_rw [he]
  unfold actualTorusHaar
  rw [integral_fintype_prod_eq_prod]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hp : (∏ i ∈ Finset.univ.erase j,∫ q,K i q)=1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp [K,(Finset.mem_erase.mp hi).1,actual_circle_kernel_mass]
  rw [hp,mul_one]
  simp only [K,if_pos rfl]
  exact actual_circle_kernel_jet_cost t ht ht2

theorem actual_product_kernel_supported (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (q : ActualTorus d) (hq : (actualProductKernel t ht ht2).value q≠0) :
    ∃ x : d→ℝ,actualTorusFold x=q ∧ ∀ j,|x j|<t := by
  choose x hx hEq using fun j=>actual_circle_representative (q j)
  refine ⟨x,funext hEq,?_⟩
  intro j
  by_contra hj
  have hz : actualCircleKernel t ht ht2 (q j)=0 := by
    rw [←hEq j]
    change (t*actualBumpMass)⁻¹*actualCircleBump t ht ht2 (x j:UnitAddCircle)=0
    rw [actual_circle_bump_coe _ _ _ _ (hx j),(actual_scaled_bump_zero _ _ ht (le_of_not_gt hj)).1,mul_zero]
  exact hq (Finset.prod_eq_zero (Finset.mem_univ j) hz)

#print axioms IwaniecMartin.actualProductKernel
#print axioms IwaniecMartin.actual_product_kernel_mass
#print axioms IwaniecMartin.actual_product_kernel_jet_cost
#print axioms IwaniecMartin.actual_product_kernel_supported
end IwaniecMartin
