import LiebActualDirichletConfigMultiplier

/-! Literal chamber sign preserves the compact-domain Dirichlet
graph when the original wall quotient is square integrable. The
regularized sign multiplier is smooth with bounded jets for each
positive epsilon. The singular product derivative disappears by
the original quotient estimate, and strong Dirichlet closure
retains actual domain approximation. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_regularized_wall_sign_jet_bound (ε t : ℝ) (hε : 0<ε) :
    |regularizedWallSignJet ε t|≤ε⁻¹ := by
  let q := Real.sqrt (t^2+ε^2)
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hqε : ε≤q := (Real.le_sqrt hε.le (by positivity)).mpr (by nlinarith [sq_nonneg t])
  have hq3 : ε^3≤q^3 := pow_le_pow_left₀ hε.le hqε 3
  unfold regularizedWallSignJet
  rw [abs_of_nonneg (by positivity)]
  change ε^2/q^3≤ε⁻¹
  apply (div_le_iff₀ (by positivity : 0<q^3)).mpr
  have h := mul_le_mul_of_nonneg_left hq3 (inv_nonneg.mpr hε.le)
  calc
    ε^2=ε⁻¹*ε^3 := by field_simp [hε.ne']
    _ ≤ ε⁻¹*q^3 := h

theorem actual_config_Dirichlet_smooth_wall_sign (Ω : Set X) (L : X→L[ℝ]ℝ)
    (v : X→ℝ) (w : I→X→ℝ) (hF : ActualConfigDirichletGraph Ω v w) (ε : ℝ) (hε : 0<ε) :
    ActualConfigDirichletGraph Ω
      (fun x=>regularizedWallSign ε (L x)*v x)
      (fun i x=>regularizedWallSign ε (L x)*w i x+
        (L (actualParticleCoordinateDirection i.1 i.2)*regularizedWallSignJet ε (L x))*v x) := by
  let η x := regularizedWallSign ε (L x)
  let Dη (i : I) (x : X) := L (actualParticleCoordinateDirection i.1 i.2)*regularizedWallSignJet ε (L x)
  have hη : Continuous η := (actual_regularized_wall_sign_smooth ε hε).continuous.comp L.continuous
  have hJ0 : Continuous (regularizedWallSignJet ε) := by
    unfold regularizedWallSignJet
    exact continuous_const.div ((Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)).pow 3)
      (fun x=>pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity : 0<x^2+ε^2)).ne')
  have hDη (i : I) : Continuous (Dη i) := continuous_const.mul (hJ0.comp L.continuous)
  have hDer (i : I) Y z t : HasDerivAt (fun s=>η (i.1.insertNth (i.2.insertNth s z) Y))
      (Dη i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
    have h := L.hasFDerivAt.comp_hasDerivAt t (actual_particle_coordinate_path_derivative i.1 i.2 Y z t)
    have hd := (actual_regularized_wall_sign_derivative ε (L (i.1.insertNth (i.2.insertNth t z) Y)) hε).comp t h
    simpa only [η,Dη,Function.comp_def,mul_comm] using hd
  let C : ℝ := (∑ i : I,|L (actualParticleCoordinateDirection i.1 i.2)|)*ε⁻¹
  have hC : 0≤C := by unfold C; positivity
  have hB (i : I) (x : X) : ‖Dη i x‖≤C := by
    rw [Real.norm_eq_abs]
    unfold Dη C
    rw [abs_mul]
    exact mul_le_mul (Finset.single_le_sum (f:=fun i : I=>|L (actualParticleCoordinateDirection i.1 i.2)|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ i)) (actual_regularized_wall_sign_jet_bound ε (L x) hε)
      (abs_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  exact actual_config_Dirichlet_multiplier Ω v w hF η Dη hη hDη hDer 1 C zero_le_one hC
    (fun x=>by simpa only [Real.norm_eq_abs] using actual_regularized_wall_sign_bound ε (L x) hε) hB

theorem actual_config_Dirichlet_wall_sign (Ω : Set X) (L : X→L[ℝ]ℝ)
    (v : X→ℝ) (w : I→X→ℝ) (hF : ActualConfigDirichletGraph Ω v w)
    (hV : Measurable v) (hW : ∀ i,Measurable (w i))
    (hRatio : Integrable (fun x=>(v x/L x)^2)) (hZero : ∀ᵐ x ∂volume,L x=0→v x=0) :
    ActualConfigDirichletGraph Ω (fun x=>literalWallSign (L x)*v x)
      (fun i x=>literalWallSign (L x)*w i x) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε n : 0<ε n := by unfold ε; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hM := actual_config_Dirichlet_graph_memLp Ω v w hF
  have hvI := (memLp_two_iff_integrable_sq hM.1.aestronglyMeasurable).mp hM.1
  have hwI i := (memLp_two_iff_integrable_sq (hM.2 i).aestronglyMeasurable).mp (hM.2 i)
  have hV' := actual_wall_sign_multiplier_L2 volume (fun x=>L x) v L.continuous.measurable hV hvI ε hε hεT
  have hW' i := actual_wall_sign_gradient_L2 volume (fun x=>L x) v (w i) (L (actualParticleCoordinateDirection i.1 i.2))
    L.continuous.measurable hV (hW i) hRatio (hwI i) hZero ε hε hεT
  have hχ : Measurable (fun x=>literalWallSign (L x)) :=
    L.continuous.measurable.div (continuous_abs.measurable.comp L.continuous.measurable)
  have hVM : MemLp (fun x=>literalWallSign (L x)*v x) 2 :=
    (memLp_two_iff_integrable_sq (hχ.mul hV).aestronglyMeasurable).mpr hV'.2.1
  have hWM i : MemLp (fun x=>literalWallSign (L x)*w i x) 2 :=
    (memLp_two_iff_integrable_sq (hχ.mul (hW i)).aestronglyMeasurable).mpr (hW' i).2.1
  apply actual_config_Dirichlet_graph_strong_closed Ω
    (fun n x=>regularizedWallSign (ε n) (L x)*v x)
    (fun n i x=>regularizedWallSign (ε n) (L x)*w i x+
      (L (actualParticleCoordinateDirection i.1 i.2)*regularizedWallSignJet (ε n) (L x))*v x)
    _ _ (fun n=>actual_config_Dirichlet_smooth_wall_sign Ω L v w hF (ε n) (hε n)) hVM hWM
  · simpa only [Real.norm_eq_abs,sq_abs] using hV'.2.2
  · intro i
    simpa only [Real.norm_eq_abs,sq_abs] using (hW' i).2.2

theorem actual_config_Dirichlet_particle_sign (Ω : Set X)
    (v : X→ℝ) (w : I→X→ℝ) (hF : ActualConfigDirichletGraph Ω v w)
    (hV : Measurable v) (hW : ∀ i,Measurable (w i))
    (hRatio : ∀ p∈actualOrderedParticleWalls N,Integrable (fun x=>(v x/actualParticleWall p.1 p.2 x)^2)) :
    ActualConfigDirichletGraph Ω (fun x=>actualParticleChamberSign N d x*v x)
      (fun i x=>actualParticleChamberSign N d x*w i x) := by
  let J := Fin (N+1)×Fin (N+1)
  let U := actualOrderedParticleWalls N
  let S (B : Finset J) (x : X) := ∏ p∈B,literalWallSign (actualParticleWall p.1 p.2 x)
  have hSM (B : Finset J) : Measurable (S B) := by
    apply Finset.measurable_prod
    intro p hp
    exact (actualParticleWall p.1 p.2).continuous.measurable.div (continuous_abs.measurable.comp (actualParticleWall p.1 p.2).continuous.measurable)
  have hBound (B : Finset J) (x : X) : |S B x|≤1 := by
    unfold S
    rw [←Real.norm_eq_abs,norm_prod]
    simp_rw [Real.norm_eq_abs]
    exact (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun p _=>actual_wall_sign_bound (actualParticleWall p.1 p.2 x))).trans_eq Finset.prod_const_one
  have hG (B : Finset J) (hB : B⊆U) : ActualConfigDirichletGraph Ω
      (fun x=>S B x*v x) (fun i x=>S B x*w i x) := by
    induction B using Finset.induction_on with
    | empty => simpa [S] using hF
    | @insert p B hp ih =>
      have hMem : p∈U := hB (Finset.mem_insert_self _ _)
      have hp' : p.1<p.2 := (Finset.mem_filter.mp hMem).2
      have hB' : B⊆U := fun q hq=>hB (Finset.mem_insert_of_mem hq)
      let L := actualParticleWall (d:=d) p.1 p.2
      have hR : Integrable (fun x=>(S B x*v x/L x)^2) := by
        apply (hRatio p hMem).mono' ((((hSM B).mul hV).div L.continuous.measurable).pow_const 2).aestronglyMeasurable
        filter_upwards [] with x
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have he : S B x*v x/L x=S B x*(v x/L x) := by ring
        rw [he,mul_pow]
        have hS : (S B x)^2≤1 := by simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hBound B x)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (sq_nonneg (v x/L x))
      have hZ : ∀ᵐ x ∂volume,L x=0→S B x*v x=0 := by
        filter_upwards [actual_particle_wall_ae_nonzero (d:=d) p.1 p.2 hp'.ne] with x hx hz
        exact (hx hz).elim
      have h := actual_config_Dirichlet_wall_sign Ω L (fun x=>S B x*v x) (fun i x=>S B x*w i x)
        (ih hB') ((hSM B).mul hV) (fun i=>(hSM B).mul (hW i)) hR hZ
      simpa only [S,L,Finset.prod_insert hp,mul_assoc] using h
  have he (x : X) : actualParticleChamberSign N d x=S U x := actual_wall_sign_product U (fun p=>actualParticleWall p.1 p.2 x)
  simp_rw [he]
  exact hG U (Finset.Subset.refl _)

#print axioms actual_regularized_wall_sign_jet_bound
#print axioms actual_config_Dirichlet_smooth_wall_sign
#print axioms actual_config_Dirichlet_wall_sign
#print axioms actual_config_Dirichlet_particle_sign
end LiebFiniteSpinSewing
