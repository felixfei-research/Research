import SemidiskHalfPlaneTrace
import SemidiskTangentMeasure
import Mathlib.Topology.UniformSpace.UniformConvergence
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

def blowupProfile (U : Point→ℝ) (r : ℝ) (p : Point) := U (r*p.1,r*p.2)/r

structure TangentGreenInput (U : Point→ℝ) (k g : ℝ) (φ : CartesianTest) where
  graph : ℝ→ℝ
  fluxDensity : ℝ→ℝ
  L : ℝ
  C : ℝ
  B : ℝ
  Lpos : 0<L
  Cnonneg : 0≤C
  Bnonneg : 0≤B
  φcont : Continuous φ.test
  vertical : ∀ x u v,|φ.test (x,u)-φ.test (x,v)|≤C*|u-v|
  supNorm : ∀ x y,|φ.test (x,y)|≤B
  graphZero : graph 0=0
  graphDeriv : HasDerivAt graph 0 0
  graphMeas : Measurable graph
  densityInt : LocallyIntegrable fluxDensity volume
  fluxLebesgue : Tendsto (fun r : ℝ => (∫ x in (-r*L)..(r*L), |fluxDensity x-g|)/r)
      (𝓝[>] 0) (𝓝 0)
  tangentSupport : ∀ x∉Icc (-L) L,φ.test (x,0)=0
  domination : ∀ r : ℝ,0<r → ∀ p,|blowupProfile U r p|≤C*(‖p‖+1)
  weakMeas : ∀ r : ℝ,AEStronglyMeasurable (fun p : Point=>blowupProfile U r p*φ.laplacian p) volume
  zMeas : ∀ r : ℝ,AEStronglyMeasurable (fun p : Point=>blowupProfile U r p*φ.test p) volume
  weakIntegrable : Integrable (fun p : Point=>C*(‖p‖+1)*|φ.laplacian p|)
  zIntegrable : Integrable (fun p : Point=>C*(‖p‖+1)*|φ.test p|)
  scaleGreen : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∫ p,blowupProfile U r p*φ.laplacian p)+r^2*k^2*(∫ p,blowupProfile U r p*φ.test p) =
        ∫ x in Icc (-L) L,φ.test (x,graph (r*x)/r)*fluxDensity (r*x)

theorem scaled_green_weak_limit
    (U W : Point→ℝ) (k g : ℝ) (φ : CartesianTest) (m : TangentGreenInput U k g φ)
    (hW : Continuous W) (hLap : Measurable φ.laplacian)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    (hPoint : ∀ p,Tendsto (fun n=>blowupProfile U (r n) p) atTop (𝓝 (W p))) :
    (∫ p,W p*φ.laplacian p) = g*(∫ x,φ.test (x,0)) ∧
      Integrable (fun p=>W p*φ.laplacian p) := by
  have hPos := hr.eventually self_mem_nhdsWithin
  have hN : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  have hTe : Tendsto (fun n=>∫ x in Icc (-m.L) m.L,
      φ.test (x,m.graph (r n*x)/(r n))*m.fluxDensity (r n*x)) atTop
      (𝓝 (g*∫ x in Icc (-m.L) m.L,φ.test (x,0))) :=
    (tangent_graph_measure_real_test m.graph m.fluxDensity g m.L m.C m.B m.Lpos m.Cnonneg
      m.Bnonneg φ.test m.φcont m.vertical m.supNorm m.graphZero m.graphDeriv m.graphMeas
      m.densityInt m.fluxLebesgue).comp hr
  have hLimA : Tendsto (fun n=>∫ p,blowupProfile U (r n) p*φ.laplacian p) atTop
      (𝓝 (∫ p,W p*φ.laplacian p)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p=>m.C*(‖p‖+1)*|φ.laplacian p|)
    · exact Eventually.of_forall fun n=>m.weakMeas (r n)
    · filter_upwards [hPos] with n hn
      filter_upwards with p
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (m.domination _ hn p) (abs_nonneg _)
    · exact m.weakIntegrable
    · exact ae_of_all _ fun p=>(hPoint p).mul tendsto_const_nhds
  have hLimB : Tendsto (fun n=>∫ p,blowupProfile U (r n) p*φ.test p) atTop
      (𝓝 (∫ p,W p*φ.test p)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p=>m.C*(‖p‖+1)*|φ.test p|)
    · exact Eventually.of_forall fun n=>m.zMeas (r n)
    · filter_upwards [hPos] with n hn
      filter_upwards with p
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (m.domination _ hn p) (abs_nonneg _)
    · exact m.zIntegrable
    · exact ae_of_all _ fun p=>(hPoint p).mul tendsto_const_nhds
  have hLim : Tendsto (fun n=>(∫ p,blowupProfile U (r n) p*φ.laplacian p)+
       (r n)^2*k^2*(∫ p,blowupProfile U (r n) p*φ.test p)) atTop
       (𝓝 (∫ p,W p*φ.laplacian p)) := by
    simpa using hLimA.add ((((hN.pow 2).mul_const (k^2)).mul hLimB))
  have hEq : (∫ p,W p*φ.laplacian p) = g*(∫ x in Icc (-m.L) m.L,φ.test (x,0)) := by
    apply tendsto_nhds_unique hLim
    apply hTe.congr'
    filter_upwards [hr.eventually m.scaleGreen] with n hn
    exact hn.symm
  constructor
  · rw [hEq]
    congr 1
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x∈Icc (-m.L) m.L
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,m.tangentSupport x hx]
  · apply Integrable.mono' m.weakIntegrable
      ((hW.measurable.mul hLap).aestronglyMeasurable)
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact le_of_tendsto (hPoint p).abs (hPos.mono fun n hn=>m.domination _ hn p)

theorem actual_blowup_cluster_unique
    (U W : Point→ℝ) (k g : ℝ) (hW : Continuous W)
    (hU : ∀ p : Point,p.2<0 → U p=0)
    (green : ∀ φ : CartesianTest,TangentGreenInput U k g φ)
    (hLap : ∀ φ : CartesianTest,Measurable φ.laplacian)
    (weyl : ∀ w : Point→ℝ, Continuous w → IsWeakHarmonic w → AnalyticOnNhd ℝ w univ)
    (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝[>] 0))
    (hPoint : ∀ p,Tendsto (fun n=>blowupProfile U (r n) p) atTop (𝓝 (W p))) :
    W=fun p=>g*max p.2 0 := by
  have hZ p (hp : p.2<0) : W p=0 := by
    have h : (fun n=>blowupProfile U (r n) p) =ᶠ[atTop] fun _=>0 := by
      filter_upwards [hr.eventually self_mem_nhdsWithin] with n hn
      unfold blowupProfile
      rw [hU _ (mul_neg_of_pos_of_neg hn hp),zero_div]
    exact tendsto_nhds_unique_of_eventuallyEq (hPoint p) tendsto_const_nhds h
  exact identify_half_plane_blowup W hW g hZ
    (fun φ=>(scaled_green_weak_limit U W k g φ (green φ) hW (hLap φ) r hr hPoint).1)
    (fun φ=>(scaled_green_weak_limit U W k g φ (green φ) hW (hLap φ) r hr hPoint).2) weyl

#print axioms actual_blowup_cluster_unique
end SemidiskModel

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

theorem actual_blowup_angular_uniform
    (U : Point→ℝ) (k g : ℝ)
    (hU : ∀ p : Point,p.2<0 → U p=0)
    (green : ∀ φ : CartesianTest,TangentGreenInput U k g φ)
    (hLap : ∀ φ : CartesianTest,Measurable φ.laplacian)
    (weyl : ∀ w : Point→ℝ, Continuous w → IsWeakHarmonic w → AnalyticOnNhd ℝ w univ)
    (compact : ∀ r : ℕ→ℝ,Tendsto r atTop (𝓝[>] 0) →
      ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ W : Point→ℝ,Continuous W ∧
        ∀ K : Set Point,IsCompact K →
          TendstoUniformlyOn (fun n=>blowupProfile U (r (σ n))) W atTop K) :
    ∀ ε>0,∀ᶠ r : ℝ in 𝓝[>] 0,∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε := by
  intro ε hε
  by_contra h
  have hf : ∃ᶠ r : ℝ in 𝓝[>] 0,¬(∀ θ∈Ioo (0:ℝ) Real.pi,
      |U (r*Real.cos θ,r*Real.sin θ)/r-g*Real.sin θ|≤ε) := not_eventually.1 h
  obtain ⟨r,hr,hbad⟩ := frequently_iff_seq_forall.1 hf
  obtain ⟨σ,hσ,W,hW,hK⟩ := compact r hr
  have hPoint p : Tendsto (fun n=>blowupProfile U (r (σ n)) p) atTop (𝓝 (W p)) :=
    (hK {p} isCompact_singleton).tendsto_at (by simp)
  have hId := actual_blowup_cluster_unique U W k g hW hU green hLap weyl _ (hr.comp hσ.tendsto_atTop) hPoint
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hUu := hK K hKc
  rw [hId,Metric.tendstoUniformlyOn_iff] at hUu
  obtain ⟨n,hn⟩ := (hUu ε hε).exists
  apply hbad (σ n)
  intro θ hθ
  have hp: (Real.cos θ,Real.sin θ)∈K :=
    ⟨abs_le.mp (Real.abs_cos_le_one θ),abs_le.mp (Real.abs_sin_le_one θ)⟩
  have hN := hn _ hp
  have hs : 0≤Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  rw [dist_comm] at hN
  change dist (blowupProfile U (r (σ n)) (Real.cos θ,Real.sin θ))
    (g*max (Real.sin θ) 0)<ε at hN
  simpa [Real.dist_eq,blowupProfile,max_eq_left hs] using hN.le

#print axioms actual_blowup_angular_uniform
end SemidiskModel
