import SemidiskLipschitzCompact
import SemidiskBlowup
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology ContDiff
namespace SemidiskPhysical

def physicalBlowup (U:Point→ℝ) (r:ℝ) (p:Point):ℝ:=U (r • p)/r

theorem physicalBlowup_lipschitz {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    {r:ℝ} (hr:0<r) : LipschitzWith C (physicalBlowup U r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=hU.dist_le_mul (r•x) (r•y)
  rw [Real.dist_eq,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
  rw [Real.dist_eq,physicalBlowup,physicalBlowup,←sub_div,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).2
  rw [dist_eq_norm]
  nlinarith

theorem halfplane_cluster_unique {W:Point→ℝ} {C:NNReal} (hW:LipschitzWith C W)
    (g:ℝ) (hZ:∀ p:Point,p.2<0→W p=0)
    (hGreen:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫ p,W p*planarLaplacian φ p)=g*(∫ x:ℝ,φ (x,0))) :
    W=fun p=>g*max p.2 0 := by
  let P:Point→ℝ:=fun p=>max p.2 0
  have hP:LipschitzWith 1 P:=LipschitzWith.prod_snd.max_const 0
  let D:=W-g•P
  have hGP:LipschitzWith ‖g‖₊ (g•P):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |g*P x-g*P y| ≤ |g| * dist x y
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hP.dist_le_mul x y) (abs_nonneg _)
  have hD:LipschitzWith (C+‖g‖₊) D:=hW.sub hGP
  have hWeak:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫ p,D p*planarLaplacian φ p)=0:=by
    intro φ hφ hc
    have hI:Integrable (fun p=>W p*planarLaplacian φ p):=(hW.continuous.mul (lap_continuous hφ)).integrable_of_hasCompactSupport (lap_compact hc).mul_left
    have hJ:Integrable (fun p=>P p*planarLaplacian φ p):=(hP.continuous.mul (lap_continuous hφ)).integrable_of_hasCompactSupport (lap_compact hc).mul_left
    have he:(fun p=>D p*planarLaplacian φ p)=(fun p=>W p*planarLaplacian φ p-g*(P p*planarLaplacian φ p)):=by
      funext p;change (W p-g*P p)*_= _;ring
    rw [he,integral_sub hI (hJ.const_mul _),integral_const_mul,hGreen φ hφ hc]
    have H:=actual_halfplane_source hφ hc
    change (∫ p,P p*planarLaplacian φ p)=_ at H
    rw [H,sub_self]
  have Hd0:∀ p:Point,p.2<0→D p=0:=by
    intro p hp
    change W p-g*max p.2 0=0
    rw [hZ p hp,max_eq_right hp.le,mul_zero,sub_zero]
  have H:=weak_harmonic_zero_halfplane hD hWeak Hd0
  funext p
  exact sub_eq_zero.mp (congrFun H p)

theorem actual_blowup_cluster {U:Point→ℝ} {C:NNReal} (hU:LipschitzWith C U)
    (hZ:∀ p:Point,p.2≤0→U p=0) (g:ℝ)
    (hGreen:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      Tendsto (fun r:ℝ=>∫ p,physicalBlowup U r p*planarLaplacian φ p) (𝓝[>] 0)
        (𝓝 (g*(∫ x:ℝ,φ (x,0)))))
    (r:ℕ→ℝ) (hr:Tendsto r atTop (𝓝[>] 0)) (hrp:∀ n,0<r n) :
    ∃ σ:ℕ→ℕ,StrictMono σ ∧
      ∀ K:Set Point,IsCompact K→TendstoUniformlyOn (fun n=>physicalBlowup U (r (σ n))) (fun p=>g*max p.2 0) atTop K := by
  obtain ⟨σ,hσ,W,hW,hlim⟩:=lipschitz_subseq_local_uniform (fun n=>physicalBlowup U (r n))
    (fun n=>physicalBlowup_lipschitz hU (hrp n)) (fun n=>by simp [physicalBlowup,hZ 0 (by simp)])
  have hPoint(p:Point):Tendsto (fun n=>physicalBlowup U (r (σ n)) p) atTop (𝓝 (W p)):=
    (hlim {p} isCompact_singleton).tendsto_at (by simp)
  have h0:∀ p:Point,p.2<0→W p=0:=by
    intro p hp
    apply tendsto_nhds_unique (hPoint p)
    have H:∀ n,physicalBlowup U (r (σ n)) p=0:=by
      intro n
      unfold physicalBlowup
      rw [hZ _ (show r (σ n)*p.2≤0 from mul_nonpos_of_nonneg_of_nonpos (hrp _).le hp.le),zero_div]
    simp_rw [H]
    exact tendsto_const_nhds
  have hGreenW:∀ φ:Point→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      (∫ p,W p*planarLaplacian φ p)=g*(∫ x:ℝ,φ (x,0)):=by
    intro φ hφ hc
    have hBound(n:ℕ) (p:Point):|physicalBlowup U (r (σ n)) p|≤(C:ℝ)*‖p‖:=by
      have H:=(physicalBlowup_lipschitz hU (hrp (σ n))).dist_le_mul p 0
      simpa [physicalBlowup,hZ 0 (by simp),Real.dist_eq,dist_zero_right,abs_div] using H
    have H:Tendsto (fun n=>∫ p,physicalBlowup U (r (σ n)) p*planarLaplacian φ p) atTop
      (𝓝 (∫ p,W p*planarLaplacian φ p)):=by
      apply tendsto_integral_filter_of_dominated_convergence (fun p=>(C:ℝ)*‖p‖*|planarLaplacian φ p|)
      · exact Eventually.of_forall (fun n=>((physicalBlowup_lipschitz hU (hrp (σ n))).continuous.mul (lap_continuous hφ)).aestronglyMeasurable)
      · exact Eventually.of_forall (fun n=>ae_of_all _ (fun p=>by
          rw [Real.norm_eq_abs,abs_mul]
          exact mul_le_mul_of_nonneg_right (hBound n p) (abs_nonneg _)))
      · exact ((continuous_const.mul continuous_norm).mul (lap_continuous hφ).abs).integrable_of_hasCompactSupport (lap_compact hc).abs.mul_left
      · exact ae_of_all _ (fun p=>(hPoint p).mul tendsto_const_nhds)
    exact tendsto_nhds_unique H ((hGreen φ hφ hc).comp (hr.comp hσ.tendsto_atTop))

  have hId:=halfplane_cluster_unique hW g h0 hGreenW
  exact ⟨σ,hσ,by simpa only [hId] using hlim⟩

#print axioms physicalBlowup_lipschitz
#print axioms halfplane_cluster_unique
#print axioms actual_blowup_cluster
end SemidiskPhysical
