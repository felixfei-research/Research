import LondonActualCompactSpinCoulombMaps
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable (hDim:finrank ℝ LondonSpace=3)(b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(y:S→LondonSpace)
abbrev LondonSpinScalarL2 := Lp ℂ 2 (londonManyMeasure μ S)

def londonSpinCoreComponentForm (σ:S→Fin 2)(f g:LondonCompactSpinCore A c):ℂ:=
  (1/2:ℂ)*(∑i:S,∑j:Fin 3,⟪londonCompactSpinGradLinear μ b σ i j f,londonCompactSpinGradLinear μ b σ i j g⟫_ℂ)+
  ((londonGlobalFormShift S+londonNuclearConstant y:ℝ):ℂ)*⟪londonCompactSpinMassLinear μ σ f,londonCompactSpinMassLinear μ σ g⟫_ℂ-
  (∑i:S,∑j:S,⟪londonCompactSpinNuclearLinear μ y hDim σ i j f,londonCompactSpinNuclearLinear μ y hDim σ i j g⟫_ℂ)+
  (1/2:ℂ)*(∑i:S,∑j:S,⟪londonCompactSpinPairLinear μ hDim σ i j f,londonCompactSpinPairLinear μ hDim σ i j g⟫_ℂ)

def londonSpinCoreForm (f g:LondonCompactSpinCore A c):ℂ:=
  ∑σ:S→Fin 2,londonSpinCoreComponentForm μ hDim b y σ f g

lemma londonSpinCoreComponentForm_add (σ:S→Fin 2)(f g h:LondonCompactSpinCore A c):
    londonSpinCoreComponentForm μ hDim b y σ (f+g) h=
    londonSpinCoreComponentForm μ hDim b y σ f h+londonSpinCoreComponentForm μ hDim b y σ g h:=by
  unfold londonSpinCoreComponentForm
  simp_rw [map_add,inner_add_left,Finset.sum_add_distrib]
  ring

lemma londonSpinCoreComponentForm_smul (σ:S→Fin 2)(a:ℂ)(f g:LondonCompactSpinCore A c):
    londonSpinCoreComponentForm μ hDim b y σ (a•f) g=
      star a*londonSpinCoreComponentForm μ hDim b y σ f g:=by
  unfold londonSpinCoreComponentForm
  simp_rw [map_smul,inner_smul_left,←Finset.mul_sum,Complex.star_def]
  ring

lemma londonSpinCoreComponentForm_conj (σ:S→Fin 2)(f g:LondonCompactSpinCore A c):
    star (londonSpinCoreComponentForm μ hDim b y σ g f)=londonSpinCoreComponentForm μ hDim b y σ f g:=by
  unfold londonSpinCoreComponentForm
  simp only [star_add,star_sub,star_mul,star_div₀,star_one,star_ofNat,Complex.star_def,
    Complex.conj_ofReal,_root_.map_sum,inner_conj_symm]
  ring

lemma londonSpinCoreForm_add (f g h:LondonCompactSpinCore A c):
    londonSpinCoreForm μ hDim b y (f+g) h=londonSpinCoreForm μ hDim b y f h+londonSpinCoreForm μ hDim b y g h:=by
  unfold londonSpinCoreForm
  simp_rw [londonSpinCoreComponentForm_add,Finset.sum_add_distrib]

lemma londonSpinCoreForm_smul (a:ℂ)(f g:LondonCompactSpinCore A c):
    londonSpinCoreForm μ hDim b y (a•f) g=star a*londonSpinCoreForm μ hDim b y f g:=by
  unfold londonSpinCoreForm
  simp_rw [londonSpinCoreComponentForm_smul,Finset.mul_sum]

lemma londonSpinCoreForm_conj (f g:LondonCompactSpinCore A c):
    star (londonSpinCoreForm μ hDim b y g f)=londonSpinCoreForm μ hDim b y f g:=by
  unfold londonSpinCoreForm
  rw [star_sum]
  simp_rw [londonSpinCoreComponentForm_conj]

theorem londonSpinCoreComponentForm_diag (σ:S→Fin 2)(f:LondonCompactSpinCore A c):
    (londonSpinCoreComponentForm μ hDim b y σ f f).re=
      londonGlobalCoreEnergy μ b y (fun q=>f.val q σ)+
      londonGlobalFormShift S*londonGlobalCoreMass μ (fun q=>f.val q σ):=by
  let ν:=londonManyMeasure μ S
  have M:Integrable (fun q=>‖f.val q σ‖^2) ν:=
    ((londonCompactSpinCore_smooth f σ).continuous.memLp_of_hasCompactSupport (londonCompactSpinCore_compact f σ) : MemLp _ 2 ν).norm.integrable_sq
  have N:∀i j:S,Integrable (fun q=>londonCoulombKernel (y i) (q j)*‖f.val q σ‖^2) ν:=
    fun i j=>londonSpinNuclearWeight_integrable μ y hDim σ i j f
  have P:∀i j:S,Integrable (fun q=>londonCoulombKernel (q i) (q j)*‖f.val q σ‖^2) ν:=
    fun i j=>londonSpinPairWeight_integrable μ hDim σ i j f
  have hSplit:=(london_full_Coulomb_integral_split μ y (fun q=>f.val q σ) M N P).2
  unfold londonSpinCoreComponentForm londonGlobalCoreEnergy londonGlobalCoreKinetic londonGlobalCoreSiteKinetic londonGlobalCoreMass
  have hHalf:(1/2:ℂ)=((1/2:ℝ):ℂ):=by norm_num
  rw [hHalf]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have H (x:Lp ℂ 2 (londonManyMeasure μ S)) : (⟪x,x⟫_ℂ).re=‖x‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
  simp_rw [Complex.re_sum,H,londonCompactSpinMass_norm,londonCompactSpinGrad_norm,
    londonCompactSpinNuclear_norm,londonCompactSpinPair_norm]
  rw [hSplit]
  unfold londonNuclearConstant
  ring

/-- The explicitly shifted Coulomb sesquilinear form on the physical
complex spin core has its literal diagonal and H¹ coercivity. -/
theorem londonSpinCoreForm_diag (f:LondonCompactSpinCore A c):
    (londonSpinCoreForm μ hDim b y f f).re=
    londonSpinfulLiteralEnergy μ b (londonLiteralCoulombPotential y) f.val+
      londonGlobalFormShift S*londonSpinfulMass μ f.val:=by
  unfold londonSpinCoreForm
  rw [Complex.re_sum]
  simp_rw [londonSpinCoreComponentForm_diag]
  unfold londonGlobalCoreEnergy londonGlobalCoreKinetic londonGlobalCoreSiteKinetic londonGlobalCoreMass londonSpinfulMass
  rw [london_compact_literal_energy_split μ hDim b y f.val (londonCompactSpinCore_smooth f) (londonCompactSpinCore_compact f)]
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]

theorem londonSpinCoreForm_bounds (f:LondonCompactSpinCore A c):
    let M:=londonSpinfulMass μ f.val
    let K:=∑σ:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.val q σ)
    let Q:=(londonSpinCoreForm μ hDim b y f f).re
    (1/4:ℝ)*K+M≤Q ∧
    Q≤(1+(Fintype.card S:ℝ)+londonGlobalFormShift S+londonNuclearConstant y+(Fintype.card S:ℝ)^2)*(K+M):=by
  intro M K Q
  have H(σ:S→Fin 2):=actual_london_global_core_shifted_coercivity μ hDim b y (fun q=>f.val q σ)
    (londonCompactSpinCore_smooth f σ) (londonCompactSpinCore_compact f σ)
  have L:=Finset.sum_le_sum (fun σ (_:σ∈(Finset.univ:Finset (S→Fin 2)))=>(H σ).1)
  have U:=Finset.sum_le_sum (fun σ (_:σ∈(Finset.univ:Finset (S→Fin 2)))=>(H σ).2)
  unfold Q londonSpinCoreForm M londonSpinfulMass K
  rw [Complex.re_sum]
  simp_rw [londonSpinCoreComponentForm_diag]
  change (1/4:ℝ)*(∑σ:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.val q σ))+
      (∑σ:S→Fin 2,londonGlobalCoreMass μ (fun q=>f.val q σ))≤_ ∧ _≤_
  constructor
  · simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using L
  · simpa only [Finset.sum_add_distrib,←Finset.mul_sum] using U

#print axioms londonSpinCoreForm_diag
#print axioms londonSpinCoreForm_bounds
end
end LondonLower
