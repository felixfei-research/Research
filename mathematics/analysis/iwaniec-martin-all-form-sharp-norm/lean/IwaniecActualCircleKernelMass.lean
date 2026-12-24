import IwaniecActualCircleBump

/-! Exact positive normalization and L¹ derivative cost of the actual
compact circle kernel. The real-line bump is integrated on its support;
scaling is literal, so the derivative cost is independent of t before
normalization and is O(1/t) afterward. -/
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ENat
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one

theorem actual_interval_supported_bump (f : ℝ→ℝ) (hf : Continuous f)
    (hSupp : ∀ x,1≤|x|→f x=0) (a b : ℝ) (ha : a≤ -1) (hb : 1≤b) :
    (∫ x in a..b,f x)=∫ x in -1..1,f x := by
  have hL : (∫ x in a..(-1:ℝ),f x)=0 := by
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    apply hSupp
    exact (by rw [abs_of_nonpos (by linarith only [hx.2])]; linarith only [hx.2])
  have hR : (∫ x in (1:ℝ)..b,f x)=0 := by
    rw [←intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    apply hSupp
    exact (by rw [abs_of_nonneg (by linarith only [hx.1])]; exact hx.1)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) a (-1:ℝ)) (hf.intervalIntegrable (μ:=volume) (-1:ℝ) 1)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) a 1) (hf.intervalIntegrable (μ:=volume) 1 b)
  rw [hL,zero_add] at h1
  rw [hR,add_zero,←h1] at h2
  exact h2.symm

def actualBumpMass : ℝ := ∫ x in (-1:ℝ)..1,actualMollifierBump x

def actualBumpJetCost : ℝ := ∫ x in (-1:ℝ)..1,|deriv actualMollifierBump x|

theorem actual_bump_mass_pos : 0<actualBumpMass := by
  unfold actualBumpMass
  apply intervalIntegral.integral_pos (by norm_num)
    actual_mollifier_bump_properties.2.2.2.2.continuous.continuousOn
    (fun x _=>(actual_mollifier_bump_properties.1 x).1)
  exact ⟨0,by norm_num,actual_mollifier_bump_properties.2.2.1 0 (by norm_num)⟩

theorem actual_bump_jetcost_nonneg : 0≤actualBumpJetCost := by
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _=>abs_nonneg _)

theorem actual_scaled_bump_deriv (t x : ℝ) (ht : t≠0) :
    deriv (actualScaledBump t) x=t⁻¹*deriv actualMollifierBump (x/t) := by
  have hu := ((hasDerivAt_id x).div_const t)
  have hf := (actual_mollifier_bump_properties.2.2.2.2.differentiable (by norm_num) (x/t)).hasDerivAt
  have h := hf.comp x hu
  change deriv (fun x=>actualMollifierBump (x/t)) x=_
  have hd : HasDerivAt (fun x=>actualMollifierBump (x/t))
    (deriv actualMollifierBump (x/t)*(1/t)) x := h
  rw [hd.deriv]
  ring

theorem actual_circle_bump_coe_closed (t : ℝ) (ht : 0<t) (ht2 : t<1/2)
    (x : ℝ) (hx : x∈Icc (-1/2:ℝ) (1/2)) :
    actualCircleBump t ht ht2 (x:UnitAddCircle)=actualScaledBump t x ∧
    actualCircleBumpJet t ht ht2 (x:UnitAddCircle)=deriv (actualScaledBump t) x := by
  by_cases he : x=1/2
  · subst x
    have hneg : (-1/2:ℝ)∈Ico (-1/2:ℝ) (1/2) := by norm_num
    have hEq : ((1/2:ℝ):UnitAddCircle)=((-1/2:ℝ):UnitAddCircle) := by
      have h := AddCircle.coe_add_period (p:=(1:ℝ)) (-1/2:ℝ)
      convert h using 1 <;> norm_num
    rw [hEq,actual_circle_bump_coe _ _ _ _ hneg,actual_circle_bump_jet_coe _ _ _ _ hneg]
    have h1 := actual_scaled_bump_zero t (-1/2) ht (by rw [abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]; linarith)
    have h2 := actual_scaled_bump_zero t (1/2) ht (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]; linarith)
    rw [h1.1,h1.2,h2.1,h2.2]
    exact ⟨rfl,rfl⟩
  · have hI : x∈Ico (-1/2:ℝ) (1/2) := ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
    exact ⟨actual_circle_bump_coe _ _ _ _ hI,actual_circle_bump_jet_coe _ _ _ _ hI⟩

theorem actual_circle_bump_mass (t : ℝ) (ht : 0<t) (ht2 : t<1/2) :
    (∫ q : UnitAddCircle,actualCircleBump t ht ht2 q)=t*actualBumpMass := by
  rw [←UnitAddCircle.intervalIntegral_preimage (-1/2:ℝ)]
  have he : (-1/2+1:ℝ)=1/2 := by norm_num
  rw [he]
  have hEq : (∫ x in (-1/2:ℝ)..1/2,actualCircleBump t ht ht2 (x:UnitAddCircle)) =
      ∫ x in (-1/2:ℝ)..1/2,actualScaledBump t x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1/2:ℝ)≤1/2)] at hx
    exact (actual_circle_bump_coe_closed _ _ _ _ hx).1
  rw [hEq]
  unfold actualScaledBump
  rw [intervalIntegral.integral_comp_div _ ht.ne',smul_eq_mul,actualBumpMass]
  have ha : (-1/2:ℝ)/t≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
  have hb : 1≤(1/2:ℝ)/t := (le_div_iff₀ ht).mpr (by linarith)
  rw [actual_interval_supported_bump _ actual_mollifier_bump_properties.2.2.2.2.continuous
    actual_mollifier_bump_properties.2.1 _ _ ha hb]

theorem actual_circle_bump_jet_mass (t : ℝ) (ht : 0<t) (ht2 : t<1/2) :
    (∫ q : UnitAddCircle,|actualCircleBumpJet t ht ht2 q|)=actualBumpJetCost := by
  rw [←UnitAddCircle.intervalIntegral_preimage (-1/2:ℝ)]
  have he : (-1/2+1:ℝ)=1/2 := by norm_num
  rw [he]
  have hEq : (∫ x in (-1/2:ℝ)..1/2,|actualCircleBumpJet t ht ht2 (x:UnitAddCircle)|) =
      ∫ x in (-1/2:ℝ)..1/2,t⁻¹*|deriv actualMollifierBump (x/t)| := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1/2:ℝ)≤1/2)] at hx
    change |actualCircleBumpJet t ht ht2 (x:UnitAddCircle)| = _
    rw [(actual_circle_bump_coe_closed _ _ _ _ hx).2,actual_scaled_bump_deriv _ _ ht.ne',
      abs_mul,abs_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [hEq,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div
    (f:=fun x=>|deriv actualMollifierBump x|) ht.ne',smul_eq_mul,←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul,
    actualBumpJetCost]
  have ha : (-1/2:ℝ)/t≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
  have hb : 1≤(1/2:ℝ)/t := (le_div_iff₀ ht).mpr (by linarith)
  have hC : Continuous (fun x=>|deriv actualMollifierBump x|) :=
    ((actual_mollifier_bump_properties.2.2.2.2.of_le
      (by simp : (1:WithTop ℕ∞)≤↑(⊤ : ℕ∞))).continuous_deriv_one).abs
  apply actual_interval_supported_bump _ hC _ _ _ ha hb
  intro x hx
  have hz := (actual_scaled_bump_zero 1 x (by norm_num) hx).2
  have he : actualScaledBump 1=actualMollifierBump := by funext y; simp [actualScaledBump]
  rw [he] at hz
  rw [hz,abs_zero]

def actualCircleKernel (t : ℝ) (ht : 0<t) (ht2 : t<1/2) : C(UnitAddCircle,ℝ) :=
  (t*actualBumpMass)⁻¹ • actualCircleBump t ht ht2

def actualCircleKernelJet (t : ℝ) (ht : 0<t) (ht2 : t<1/2) : C(UnitAddCircle,ℝ) :=
  (t*actualBumpMass)⁻¹ • actualCircleBumpJet t ht ht2

theorem actual_circle_kernel_mass (t : ℝ) (ht : 0<t) (ht2 : t<1/2) :
    (∫ q : UnitAddCircle,actualCircleKernel t ht ht2 q)=1 := by
  change (∫ q : UnitAddCircle,(t*actualBumpMass)⁻¹*actualCircleBump t ht ht2 q)=1
  rw [integral_const_mul,actual_circle_bump_mass,inv_mul_cancel₀ (mul_pos ht actual_bump_mass_pos).ne']

theorem actual_circle_kernel_jet_cost (t : ℝ) (ht : 0<t) (ht2 : t<1/2) :
    t*(∫ q : UnitAddCircle,|actualCircleKernelJet t ht ht2 q|)=actualBumpJetCost/actualBumpMass := by
  change t*(∫ q : UnitAddCircle,|(t*actualBumpMass)⁻¹*actualCircleBumpJet t ht ht2 q|)=_
  simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (mul_pos ht actual_bump_mass_pos).le)]
  rw [integral_const_mul,actual_circle_bump_jet_mass]
  field_simp [ht.ne',actual_bump_mass_pos.ne']

#print axioms IwaniecMartin.actual_bump_mass_pos
#print axioms IwaniecMartin.actual_circle_bump_mass
#print axioms IwaniecMartin.actual_circle_bump_jet_mass
#print axioms IwaniecMartin.actual_circle_kernel_mass
#print axioms IwaniecMartin.actual_circle_kernel_jet_cost
end IwaniecMartin
