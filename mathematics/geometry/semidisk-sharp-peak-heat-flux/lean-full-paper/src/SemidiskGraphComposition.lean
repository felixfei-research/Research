import SemidiskLpComposition
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem actualGradient_comp (ψ:ℝ→ℝ) (hψ:ContDiff ℝ ∞ ψ) (f:Point→ℝ)
    (hf:ContDiff ℝ ∞ f) (z:Point) :
    actualGradient (ψ ∘ f) z=deriv ψ (f z) • actualGradient f z := by
  have hD:HasDerivAt ψ (deriv ψ (f z)) (f z):=(hψ.differentiable (by simp) (f z)).hasDerivAt
  have hd := (hD.comp_hasFDerivAt z (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  unfold actualGradient
  rw [hd]
  ext i
  fin_cases i <;> rfl

theorem comp_support (ψ:ℝ→ℝ) (h0:ψ 0=0) (f:Point→ℝ) :
    Function.support (ψ ∘ f)⊆Function.support f := by
  intro z hz
  by_contra H
  exact hz (by simp [Function.notMem_support.mp H,h0])

theorem graph_comp {Ω:Set Point} (u:H10 Ω) (ψ:ℝ→ℝ) (hψ:ContDiff ℝ ∞ ψ) (h0:ψ 0=0)
    (C:ℝ) (hC:0≤C) (hD:∀ x,|deriv ψ x|≤C)
    (hLip:∀ x y,|ψ x-ψ y|≤C*|x-y|) :
    ∃ v:H10 Ω,
      ((mass Ω v:Point→ℝ)=ᵐ[(volume:Measure Point)] ψ ∘ mass Ω u) ∧
      ((grad Ω v:Point→EuclideanSpace ℝ (Fin 2))=ᵐ[(volume:Measure Point)]
        fun z=>deriv ψ (mass Ω u z) • grad Ω u z) := by
  obtain ⟨f,hf,hc,hs,hlim⟩:=smoothGraph_dense Ω u
  let x (n:ℕ):H10 Ω:=smoothGraph (f n) (hf n) (hc n) (hs n)
  have hM:Tendsto (fun n=>mass Ω (x n)) atTop (𝓝 (mass Ω u)) := (mass Ω).continuous.continuousAt.tendsto.comp hlim
  have hG:Tendsto (fun n=>grad Ω (x n)) atTop (𝓝 (grad Ω u)) := (grad Ω).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨φ,hφ,hae⟩:=(tendstoInMeasure_of_tendsto_Lp hM).exists_seq_tendsto_ae
  have hcont:Continuous (deriv ψ):=hψ.continuous_deriv (by simp)
  let c(n:ℕ):Point→ℝ:=fun z=>deriv ψ (mass Ω (x (φ n)) z)
  let d:Point→ℝ:=fun z=>deriv ψ (mass Ω u z)
  have hcm(n:ℕ):AEStronglyMeasurable (c n) volume:=hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hdm:AEStronglyMeasurable d volume:=hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hcb(n:ℕ):∀ᵐ z ∂(volume:Measure Point),|c n z|≤C:=ae_of_all _ (fun z=>hD _)
  have hdb:∀ᵐ z ∂(volume:Measure Point),|d z|≤C:=ae_of_all _ (fun z=>hD _)
  have hcl:∀ᵐ z ∂(volume:Measure Point),Tendsto (fun n=>c n z) atTop (𝓝 (d z)) := by
    filter_upwards [hae] with z hz
    exact hcont.continuousAt.tendsto.comp hz
  let M:=scalarCompose ψ hψ.continuous C hC hLip h0
  let A:=boundedMul d hdm C hC hdb (grad Ω u)
  let y(n:ℕ):H10 Ω:=smoothGraph (ψ ∘ f (φ n)) (hψ.comp (hf (φ n)))
      ((hc (φ n)).mono (comp_support ψ h0 (f (φ n))))
      ((closure_mono (comp_support ψ h0 (f (φ n)))).trans (hs (φ n)))
  have hmy(n:ℕ):mass Ω (y n)=M (mass Ω (x (φ n))) := by
    apply Lp.ext
    filter_upwards [(smoothGraph_ae (ψ ∘ f (φ n)) (hψ.comp (hf (φ n)))
      ((hc (φ n)).mono (comp_support ψ h0 (f (φ n)))) ((closure_mono (comp_support ψ h0 (f (φ n)))).trans (hs (φ n)))).1,
      scalarCompose_ae ψ hψ.continuous C hC hLip h0 (mass Ω (x (φ n))),
      (smoothGraph_ae (f (φ n)) (hf (φ n)) (hc (φ n)) (hs (φ n))).1] with z hy h' hx
    change mass Ω (y n) z=_ at hy
    change M (mass Ω (x (φ n))) z=_ at h'
    change mass Ω (x (φ n)) z=_ at hx
    rw [hy,h',Function.comp_apply,Function.comp_apply,hx]
  have hgy(n:ℕ):grad Ω (y n)=boundedMul (c n) (hcm n) C hC (hcb n) (grad Ω (x (φ n))) := by
    apply Lp.ext
    filter_upwards [(smoothGraph_ae (ψ ∘ f (φ n)) (hψ.comp (hf (φ n)))
      ((hc (φ n)).mono (comp_support ψ h0 (f (φ n)))) ((closure_mono (comp_support ψ h0 (f (φ n)))).trans (hs (φ n)))).2,
      boundedMul_ae (c n) (hcm n) C hC (hcb n) (grad Ω (x (φ n))),
      (smoothGraph_ae (f (φ n)) (hf (φ n)) (hc (φ n)) (hs (φ n))).1,
      (smoothGraph_ae (f (φ n)) (hf (φ n)) (hc (φ n)) (hs (φ n))).2] with z hy h' hx hGx
    change grad Ω (y n) z=_ at hy
    change mass Ω (x (φ n)) z=_ at hx
    change grad Ω (x (φ n)) z=_ at hGx
    rw [hy,h',actualGradient_comp ψ hψ _ (hf (φ n))]
    change _=deriv ψ (mass Ω (x (φ n)) z) • grad Ω (x (φ n)) z
    rw [hx,hGx]
  have hMlim:Tendsto (fun n=>mass Ω (y n)) atTop (𝓝 (M (mass Ω u))) := by
    simp_rw [hmy]
    exact (scalarCompose_continuous ψ hψ.continuous C hC hLip h0).continuousAt.tendsto.comp (hM.comp hφ.tendsto_atTop)
  have hGlim:Tendsto (fun n=>grad Ω (y n)) atTop (𝓝 A) := by
    simp_rw [hgy]
    exact boundedMul_limit c d hcm hdm C hC hcb hdb hcl _ _ (hG.comp hφ.tendsto_atTop)
  have hJ:Tendsto (fun n=>graphToProduct Ω (y n)) atTop (𝓝 (M (mass Ω u),A)) := hMlim.prodMk_nhds hGlim
  have hV:(M (mass Ω u),A)∈endoDirichletGraph Ω :=
    (endo_dirichlet_graph_closed Ω).mem_of_tendsto hJ (Eventually.of_forall (fun n=>(y n).property))
  let v:H10 Ω:=⟨WithLp.toLp 2 (M (mass Ω u),A),hV⟩
  exact ⟨v,scalarCompose_ae ψ hψ.continuous C hC hLip h0 (mass Ω u),boundedMul_ae d hdm C hC hdb (grad Ω u)⟩

#print axioms actualGradient_comp
#print axioms graph_comp
end SemidiskPhysical
