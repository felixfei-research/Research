import LiebActualSlackEnergyContinuity

/-! Genuine L² triangle/monotonicity followed by finite Euclidean
Minkowski, so the physical Cartesian gradient vector has the exact
manuscript slack-energy bound without an artificial dimension loss. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {X : Type*} [MeasurableSpace X]

theorem actual_scalar_L2_sqrt_triangle_majorized (μ : Measure X) (f g h : X→ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ)
    (hB : ∀ᵐ x ∂μ,|f x|≤|g x|+|h x|) :
    Real.sqrt (∫ x,(f x)^2 ∂μ)≤
      Real.sqrt (∫ x,(g x)^2 ∂μ)+Real.sqrt (∫ x,(h x)^2 ∂μ) := by
  let G := fun x=>‖g x‖
  let H := fun x=>‖h x‖
  have hG : MemLp G 2 μ := hg.norm
  have hH : MemLp H 2 μ := hh.norm
  have hMono : ‖hf.toLp f‖≤‖(hG.add hH).toLp (G+H)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp,(hG.add hH).coeFn_toLp,hB] with x hx hy hz
    rw [hx,hy,Pi.add_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa only [G,H,Real.norm_eq_abs] using hz
  have hN (v : X→ℝ) (hv : MemLp v 2 μ) : Real.sqrt (∫ x,(v x)^2 ∂μ)=‖hv.toLp v‖ := by
    rw [←actual_scalar_L2_normsq μ v hv,Real.sqrt_sq (norm_nonneg _)]
  have hGN : ‖hG.toLp G‖=Real.sqrt (∫ x,(g x)^2 ∂μ) := by
    rw [←hN G hG]
    simp only [G,Real.norm_eq_abs,sq_abs]
  have hHN : ‖hH.toLp H‖=Real.sqrt (∫ x,(h x)^2 ∂μ) := by
    rw [←hN H hH]
    simp only [H,Real.norm_eq_abs,sq_abs]
  rw [hN f hf]
  rw [MemLp.toLp_add hG hH] at hMono
  exact hMono.trans (by rw [←hGN,←hHN]; exact norm_add_le _ _)

theorem actual_scalar_L2_sqrt_scaled_majorized (μ : Measure X) (f g : X→ℝ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) (hc : 0≤c)
    (hB : ∀ᵐ x ∂μ,|f x|≤c*|g x|) :
    Real.sqrt (∫ x,(f x)^2 ∂μ)≤c*Real.sqrt (∫ x,(g x)^2 ∂μ) := by
  have hCg : MemLp (c • g) 2 μ := hg.const_smul c
  have hMono : ‖hf.toLp f‖≤‖hCg.toLp (c • g)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp,hCg.coeFn_toLp,hB] with x hx hy hz
    rw [hx,hy,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    simpa only [Real.norm_eq_abs] using hz
  rw [MemLp.toLp_const_smul c hg,norm_smul,Real.norm_of_nonneg hc] at hMono
  rw [←actual_scalar_L2_normsq μ f hf,←actual_scalar_L2_normsq μ g hg,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact hMono

theorem actual_finite_sqrt_minkowski {J : Type*} [Fintype J] (A B C : J→ℝ)
    (hA : ∀ j,0≤A j) (hB : ∀ j,0≤B j) (hC : ∀ j,0≤C j)
    (h : ∀ j,Real.sqrt (C j)≤Real.sqrt (A j)+Real.sqrt (B j)) :
    Real.sqrt (∑ j,C j)≤Real.sqrt (∑ j,A j)+Real.sqrt (∑ j,B j) := by
  let a j := Real.sqrt (A j)
  let b j := Real.sqrt (B j)
  have hAS : (∑ j,a j^2)=(∑ j,A j) := Finset.sum_congr rfl fun j _=>Real.sq_sqrt (hA j)
  have hBS : (∑ j,b j^2)=(∑ j,B j) := Finset.sum_congr rfl fun j _=>Real.sq_sqrt (hB j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [hAS,hBS] at hcs
  have hθ : (∑ j,a j*b j)≤Real.sqrt (∑ j,A j)*Real.sqrt (∑ j,B j) := by
    have he : (Real.sqrt (∑ j,A j)*Real.sqrt (∑ j,B j))^2=(∑ j,A j)*(∑ j,B j) := by
      rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun j _=>hA j),Real.sq_sqrt (Finset.sum_nonneg fun j _=>hB j)]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun j _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)).mp (by rwa [he])
  have hs : (∑ j,C j)≤∑ j,(a j+b j)^2 := Finset.sum_le_sum fun j _=>by
    have hq := (sq_le_sq₀ (Real.sqrt_nonneg (C j)) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (h j)
    rwa [Real.sq_sqrt (hC j)] at hq
  have he : (∑ j,(a j+b j)^2)=(∑ j,A j)+(∑ j,B j)+2*(∑ j,a j*b j) := by
    calc
      _ = ∑ j,(a j^2+b j^2+2*(a j*b j)) := Finset.sum_congr rfl fun j _=>by ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hAS,hBS]
  rw [he] at hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have ha := Real.sq_sqrt (Finset.sum_nonneg (s:=Finset.univ) fun j _=>hA j)
  have hb := Real.sq_sqrt (Finset.sum_nonneg (s:=Finset.univ) fun j _=>hB j)
  nlinarith only [hs,hθ,ha,hb]

#print axioms actual_scalar_L2_sqrt_triangle_majorized
#print axioms actual_scalar_L2_sqrt_scaled_majorized
#print axioms actual_finite_sqrt_minkowski
end LiebFiniteSpinSewing
