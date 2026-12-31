import SemidiskGraphComposition
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def vectorMul (V:Point→E) (hV:AEStronglyMeasurable V volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),‖V z‖≤C) (g:PlaneMass) : Lp E 2 (volume:Measure Point) :=
  let M:MemLp (fun z=>g z • V z) 2 (volume:Measure Point) :=
    ((Lp.memLp g).const_smul C).of_le ((Lp.aestronglyMeasurable g).smul hV) (by
      filter_upwards [hB] with z hz
      rw [Pi.smul_apply,norm_smul,norm_smul]
      simp only [Real.norm_eq_abs,abs_of_nonneg hC]
      calc ‖g z‖*‖V z‖≤‖g z‖*C := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
           _=C*‖g z‖ := mul_comm _ _)
  M.toLp _

theorem vectorMul_ae (V:Point→E) (hV:AEStronglyMeasurable V volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),‖V z‖≤C) (g:PlaneMass) :
    (vectorMul V hV C hC hB g:Point→E)=ᵐ[(volume:Measure Point)] fun z=>g z • V z := by
  unfold vectorMul;exact MemLp.coeFn_toLp _

theorem vectorMul_norm_le (V:Point→E) (hV:AEStronglyMeasurable V volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),‖V z‖≤C) (g:PlaneMass) :
    ‖vectorMul V hV C hC hB g‖≤C*‖g‖ := by
  have H:‖vectorMul V hV C hC hB g‖≤‖C • g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [vectorMul_ae V hV C hC hB g,Lp.coeFn_smul C g,hB] with z hz hg hv
    rw [hz,hg,Pi.smul_apply,norm_smul,norm_smul]
    simp only [Real.norm_eq_abs,abs_of_nonneg hC]
    calc ‖g z‖*‖V z‖≤‖g z‖*C := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
         _=C*‖g z‖ := mul_comm _ _
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using H

theorem vectorMul_sub (V:Point→E) (hV:AEStronglyMeasurable V volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),‖V z‖≤C) (g k:PlaneMass) :
    vectorMul V hV C hC hB g-vectorMul V hV C hC hB k=vectorMul V hV C hC hB (g-k) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (vectorMul V hV C hC hB g) (vectorMul V hV C hC hB k),
    vectorMul_ae V hV C hC hB g,vectorMul_ae V hV C hC hB k,vectorMul_ae V hV C hC hB (g-k),Lp.coeFn_sub g k] with z hz hg hk hD hG
  rw [hz]
  change vectorMul V hV C hC hB g z-vectorMul V hV C hC hB k z=_
  rw [hg,hk,hD,hG]
  exact (sub_smul (g z) (k z) (V z)).symm

theorem vectorMul_continuous (V:Point→E) (hV:AEStronglyMeasurable V volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),‖V z‖≤C) :
    Continuous (vectorMul V hV C hC hB) := by
  apply (show LipschitzWith ⟨C,hC⟩ (vectorMul V hV C hC hB) from
    LipschitzWith.of_dist_le_mul (fun x y=>by
      simp only [dist_eq_norm,NNReal.coe_mk,vectorMul_sub]
      exact vectorMul_norm_le V hV C hC hB (x-y))).continuous

theorem boundedMul_continuous (c:Point→ℝ) (hc:AEStronglyMeasurable c volume) (C:ℝ) (hC:0≤C)
    (hB:∀ᵐ z ∂(volume:Measure Point),|c z|≤C) :
    Continuous (boundedMul (E:=E) c hc C hC hB) := by
  apply (show LipschitzWith ⟨C,hC⟩ (boundedMul (E:=E) c hc C hC hB) from
    LipschitzWith.of_dist_le_mul (fun x y=>by
      simp only [dist_eq_norm,NNReal.coe_mk,boundedMul_sub]
      exact boundedMul_norm_le c hc C hC hB (x-y))).continuous

theorem actualGradient_mul (f g:Point→ℝ) (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (z:Point) :
    actualGradient (f*g) z=f z • actualGradient g z+g z • actualGradient f z := by
  unfold actualGradient
  rw [fderiv_mul (hf.differentiable (by simp)).differentiableAt (hg.differentiable (by simp)).differentiableAt]
  ext i
  fin_cases i <;> rfl

theorem graph_mul {Ω:Set Point} (u:H10 Ω) (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (C:ℝ) (hC:0≤C) (hB:∀ z,|φ z|≤C) (hG:∀ z,‖actualGradient φ z‖≤C) :
    ∃ v:H10 Ω,
      ((mass Ω v:Point→ℝ)=ᵐ[(volume:Measure Point)] fun z=>φ z*mass Ω u z) ∧
      ((grad Ω v:Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)]
        fun z=>φ z • grad Ω u z+mass Ω u z • actualGradient φ z) := by
  obtain ⟨f,hf,hc,hs,hlim⟩:=smoothGraph_dense Ω u
  let x(n:ℕ):H10 Ω:=smoothGraph (f n) (hf n) (hc n) (hs n)
  have hM:Tendsto (fun n=>mass Ω (x n)) atTop (𝓝 (mass Ω u)) := (mass Ω).continuous.continuousAt.tendsto.comp hlim
  have hGrad:Tendsto (fun n=>grad Ω (x n)) atTop (𝓝 (grad Ω u)) := (grad Ω).continuous.continuousAt.tendsto.comp hlim
  have hb:∀ᵐ z ∂(volume:Measure Point),|φ z|≤C:=ae_of_all _ hB
  have hg:∀ᵐ z ∂(volume:Measure Point),‖actualGradient φ z‖≤C:=ae_of_all _ hG
  have hgm:AEStronglyMeasurable (actualGradient φ) volume:=(endo_actual_gradient_cont (hφ.of_le (by simp))).aestronglyMeasurable
  let M:=boundedMul (E:=ℝ) φ hφ.continuous.aestronglyMeasurable C hC hb
  let N:=boundedMul (E:=EuclideanSpace ℝ (Fin 2)) φ hφ.continuous.aestronglyMeasurable C hC hb
  let P:=vectorMul (actualGradient φ) hgm C hC hg
  have hS(n:ℕ):Function.support (φ*f n)⊆Function.support (f n):=by
    intro z hz;by_contra hh;exact hz (by simp [Function.notMem_support.mp hh])
  let y(n:ℕ):H10 Ω:=smoothGraph (φ*f n) (hφ.mul (hf n))
      ((hc n).mono (hS n)) ((closure_mono (hS n)).trans (hs n))
  have hmy(n:ℕ):mass Ω (y n)=M (mass Ω (x n)) := by
    apply Lp.ext
    filter_upwards [(smoothGraph_ae (φ*f n) (hφ.mul (hf n)) ((hc n).mono (hS n)) ((closure_mono (hS n)).trans (hs n))).1,
      boundedMul_ae φ hφ.continuous.aestronglyMeasurable C hC hb (mass Ω (x n)),
      (smoothGraph_ae (f n) (hf n) (hc n) (hs n)).1] with z hy h' hx
    change mass Ω (y n) z=_ at hy
    change M (mass Ω (x n)) z=_ at h'
    change mass Ω (x n) z=_ at hx
    rw [hy,h',hx];rfl
  have hgy(n:ℕ):grad Ω (y n)=N (grad Ω (x n))+P (mass Ω (x n)) := by
    apply Lp.ext
    filter_upwards [(smoothGraph_ae (φ*f n) (hφ.mul (hf n)) ((hc n).mono (hS n)) ((closure_mono (hS n)).trans (hs n))).2,
      boundedMul_ae φ hφ.continuous.aestronglyMeasurable C hC hb (grad Ω (x n)),
      vectorMul_ae (actualGradient φ) hgm C hC hg (mass Ω (x n)),
      Lp.coeFn_add (N (grad Ω (x n))) (P (mass Ω (x n))),
      (smoothGraph_ae (f n) (hf n) (hc n) (hs n)).1,(smoothGraph_ae (f n) (hf n) (hc n) (hs n)).2] with z hy h' hp hadd hx hGx
    change grad Ω (y n) z=_ at hy
    change mass Ω (x n) z=_ at hx
    change grad Ω (x n) z=_ at hGx
    change N (grad Ω (x n)) z=_ at h'
    change P (mass Ω (x n)) z=_ at hp
    rw [hy,hadd,actualGradient_mul φ _ hφ (hf n)]
    change _=N (grad Ω (x n)) z+P (mass Ω (x n)) z
    rw [h',hp,hx,hGx]
  have hMlim:Tendsto (fun n=>mass Ω (y n)) atTop (𝓝 (M (mass Ω u))) := by
    simp_rw [hmy]
    exact (boundedMul_continuous φ hφ.continuous.aestronglyMeasurable C hC hb).continuousAt.tendsto.comp hM
  have hGlim:Tendsto (fun n=>grad Ω (y n)) atTop (𝓝 (N (grad Ω u)+P (mass Ω u))) := by
    simp_rw [hgy]
    exact ((boundedMul_continuous φ hφ.continuous.aestronglyMeasurable C hC hb).continuousAt.tendsto.comp hGrad).add
      ((vectorMul_continuous (actualGradient φ) hgm C hC hg).continuousAt.tendsto.comp hM)
  have hJ:Tendsto (fun n=>graphToProduct Ω (y n)) atTop (𝓝 (M (mass Ω u),N (grad Ω u)+P (mass Ω u))) := hMlim.prodMk_nhds hGlim
  have hV:(M (mass Ω u),N (grad Ω u)+P (mass Ω u))∈endoDirichletGraph Ω :=
    (endo_dirichlet_graph_closed Ω).mem_of_tendsto hJ (Eventually.of_forall (fun n=>(y n).property))
  let v:H10 Ω:=⟨WithLp.toLp 2 (M (mass Ω u),N (grad Ω u)+P (mass Ω u)),hV⟩
  refine ⟨v,boundedMul_ae φ hφ.continuous.aestronglyMeasurable C hC hb (mass Ω u),?_⟩
  filter_upwards [Lp.coeFn_add (N (grad Ω u)) (P (mass Ω u)),boundedMul_ae φ hφ.continuous.aestronglyMeasurable C hC hb (grad Ω u),
    vectorMul_ae (actualGradient φ) hgm C hC hg (mass Ω u)] with z hz hN hP
  change (N (grad Ω u)+P (mass Ω u)) z=_
  rw [hz]
  change N (grad Ω u) z+P (mass Ω u) z=_
  change N (grad Ω u) z=_ at hN
  change P (mass Ω u) z=_ at hP
  rw [hN,hP]

#print axioms vectorMul_continuous
#print axioms actualGradient_mul
#print axioms graph_mul
end SemidiskPhysical
