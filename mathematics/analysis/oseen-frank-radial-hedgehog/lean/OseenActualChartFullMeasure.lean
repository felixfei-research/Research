import OseenActualChartChange
open Real Set MeasureTheory Filter
noncomputable section
namespace OseenRecovery

def euclideanUnitBall : Set Vec3 := {x | vdot x x<1}

theorem chartImage_subset : chartMap '' chartDomain⊆euclideanUnitBall := by
  rintro y ⟨x,hx,rfl⟩
  have ht:0<x 0 := hx.1
  change vdot (chartMap x) (chartMap x)<1
  rw [chartMapRadius]
  have hp : Real.exp (-(x 0))<1 := by rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h0:=Real.exp_pos (-(x 0))
  nlinarith only [mul_pos h0 (sub_pos.mpr hp),hp]

theorem arccos_interior (z:ℝ) (hz:|z|<1) : 0<Real.arccos z ∧ Real.arccos z<Real.pi := by
  obtain ⟨hl,hr⟩:=abs_lt.mp hz
  have h1:=Real.arccos_pos.mpr hr
  have h2:=Real.arccos_le_pi z
  refine ⟨h1,lt_of_le_of_ne h2 ?_⟩
  intro he
  have h:=Real.cos_arccos hl.le hr.le
  rw [he,Real.cos_pi] at h
  linarith

theorem chartImage_contains_off_plane (y:Vec3) (hy:y∈euclideanUnitBall) (hy1:y 1≠0) :
    y∈chartMap '' chartDomain := by
  let ρ:=Real.sqrt (vdot y y)
  have hypos:0<vdot y y := by unfold vdot; nlinarith only [sq_nonneg (y 0),sq_pos_of_ne_zero hy1,sq_nonneg (y 2)]
  have hρ:0<ρ := Real.sqrt_pos.mpr hypos
  have hρ2:ρ^2=vdot y y := Real.sq_sqrt hypos.le
  have hρ1:ρ<1 := (Real.sqrt_lt hypos.le (by norm_num : (0:ℝ)≤1)).2 (by simpa using hy)
  have hy2sq : (y 2)^2<ρ^2 := by unfold vdot at hρ2; nlinarith only [hρ2,sq_nonneg (y 0),sq_pos_of_ne_zero hy1]
  have hy2abs : |y 2|<ρ := by simpa [abs_of_pos hρ] using (sq_lt_sq.mp hy2sq)
  let z:=y 2/ρ
  have hz:|z|<1 := by dsimp [z]; rw [abs_div,abs_of_pos hρ]; exact (div_lt_iff₀ hρ).2 (by simpa using hy2abs)
  let θ:=Real.arccos z
  obtain ⟨hθ0,hθ1⟩:=arccos_interior z hz
  have hcosθ : Real.cos θ=z := Real.cos_arccos (abs_lt.mp hz).1.le (abs_lt.mp hz).2.le
  have hρθ : ρ*Real.cos θ=y 2 := by rw [hcosθ]; dsimp [z]; field_simp [hρ.ne']
  have hsinθ : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  let σ:=ρ*Real.sin θ
  have hσ:0<σ := mul_pos hρ hsinθ
  have hσ2:σ^2=(y 0)^2+(y 1)^2 := by
    have hh : σ^2+(ρ*Real.cos θ)^2=ρ^2 := by
      dsimp [σ]
      calc
        _ = ρ^2*(Real.sin θ^2+Real.cos θ^2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
    rw [hρθ,hρ2] at hh
    unfold vdot at hh
    nlinarith only [hh]
  have hy0sq:(y 0)^2<σ^2 := by nlinarith only [hσ2,sq_pos_of_ne_zero hy1]
  have hy0abs : |y 0|<σ := by simpa [abs_of_pos hσ] using sq_lt_sq.mp hy0sq
  let u:=y 0/σ
  have hu:|u|<1 := by dsimp [u]; rw [abs_div,abs_of_pos hσ]; exact (div_lt_iff₀ hσ).2 (by simpa using hy0abs)
  let ψ:=Real.arccos u
  obtain ⟨hψ0,hψ1⟩:=arccos_interior u hu
  have hcψ:Real.cos ψ=u := Real.cos_arccos (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le
  have hσc:σ*Real.cos ψ=y 0 := by rw [hcψ]; dsimp [u]; field_simp [hσ.ne']
  have hσsSq:(σ*Real.sin ψ)^2=(y 1)^2 := by
    have hh : (σ*Real.sin ψ)^2+(σ*Real.cos ψ)^2=σ^2 := by
      calc
        _ = σ^2*(Real.sin ψ^2+Real.cos ψ^2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
    rw [hσc,hσ2] at hh
    linarith only [hh]
  have hσspos:0<σ*Real.sin ψ := mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi hψ0 hψ1)
  let φ:=if 0<y 1 then ψ else 2*Real.pi-ψ
  have hφ0:0<φ := by dsimp [φ]; split <;> linarith only [hψ0,hψ1,Real.pi_pos]
  have hφ1:φ<2*Real.pi := by dsimp [φ]; split <;> linarith only [hψ0,hψ1,Real.pi_pos]
  have hφcos:σ*Real.cos φ=y 0 := by dsimp [φ]; split <;> simp [Real.cos_two_pi_sub,hσc]
  have hφsin:σ*Real.sin φ=y 1 := by
    dsimp [φ]
    split
    · rename_i hpos
      nlinarith only [hσsSq,hσspos,hpos]
    · rename_i hneg
      rw [Real.sin_two_pi_sub]
      have hneg' : y 1<0 := lt_of_le_of_ne (le_of_not_gt hneg) hy1
      nlinarith only [hσsSq,hσspos,hneg']
  let t:=-Real.log ρ
  have ht:0<t := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hex:Real.exp (-t)=ρ := by dsimp [t]; rw [neg_neg,Real.exp_log hρ]
  let x:Vec3:=![t,θ,φ]
  refine ⟨x,?_,?_⟩
  · change 0<t ∧ 0<θ ∧ θ<Real.pi ∧ 0<φ ∧ φ<2*Real.pi
    exact ⟨ht,hθ0,hθ1,hφ0,hφ1⟩
  · funext i; fin_cases i
    · simp [chartMap,chart,x,eR,hex]
      simpa [σ,mul_assoc] using hφcos
    · simp [chartMap,chart,x,eR,hex]
      simpa [σ,mul_assoc] using hφsin
    · simp [chartMap,chart,x,eR,hex]
      exact hρθ

theorem planeNull : volume {y:Vec3|y 1=0}=0 := by
  rw [volume_pi]
  exact Measure.pi_eval_preimage_null (fun _ : Fin 3=>(volume:Measure ℝ)) (i:=1) (s:={0}) (by simp)

theorem chartImage_ae_ball : chartMap '' chartDomain =ᶠ[ae (volume:Measure Vec3)] euclideanUnitBall := by
  have h : ∀ᵐ y:Vec3 ∂volume, y 1≠0 := by rw [ae_iff]; simpa only [not_ne_iff] using planeNull
  filter_upwards [h] with y hy
  exact propext ⟨fun h=>chartImage_subset h,fun h=>chartImage_contains_off_plane y h hy⟩

theorem fullBallChangeOfVariables (g:Vec3→ℝ) :
    (∫ x in euclideanUnitBall,g x)=
      ∫ x in chartDomain,(Real.exp (-(x 0)))^3*Real.sin (x 1)*g (chartMap x) := by
  rw [←setIntegral_congr_set (f:=g) chartImage_ae_ball,chartChangeOfVariables]

#print axioms chartImage_contains_off_plane
#print axioms chartImage_ae_ball
#print axioms fullBallChangeOfVariables
end OseenRecovery
