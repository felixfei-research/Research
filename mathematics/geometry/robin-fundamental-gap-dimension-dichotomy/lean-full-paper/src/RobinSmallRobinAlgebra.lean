import RobinConstantH1
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 700000
theorem transverse_small_robin_algebra {β V P W G T C L m J : ℝ}
    (hβ : 0≤β) (hV : 0<V) (hP : 0≤P) (hW : 0≤W) (hG : 0≤G) (hT : 0≤T) (hC : 0≤C)
    (hp : P/V≤L) (hWg : W≤C*G) (hJ : J^2≤P*T*G) (hsmall : β*L*C≤1/2) :
    β*(P/V)*(m^2*V+W)-2*β^2*L*T*(m^2*V+W)≤G+β*m^2*P+2*β*m*J := by
  let p:=P/V
  have hp0 : 0≤p:=div_nonneg hP hV.le
  have hL : 0≤L:=hp0.trans hp
  have hpV : p*V=P := div_mul_cancel₀ _ hV.ne'
  have hAB : 0≤β*p := mul_nonneg hβ hp0
  have hpot := mul_le_mul_of_nonneg_left hWg hAB
  have hps := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hβ) hC
  have hps' := mul_le_mul_of_nonneg_right (hps.trans hsmall) hG
  have hpot' : β*p*W≤G/2 := by nlinarith only [hpot,hps']
  have hYoung : -(G/2+2*β^2*m^2*P*T)≤2*β*m*J := by
    have h1 : (2*β*m*J)^2≤(G/2+2*β^2*m^2*P*T)^2 := by
      have H := mul_le_mul_of_nonneg_left hJ (sq_nonneg (2*β*m))
      have H' := sq_nonneg (G/2-2*β^2*m^2*P*T)
      nlinarith only [H,H']
    have hn : 0≤G/2+2*β^2*m^2*P*T := by positivity
    have H := (sq_le_sq₀ (abs_nonneg (2*β*m*J)) hn).mp (by rwa [sq_abs])
    exact (abs_le.mp H).1
  have h1 : 2*β^2*m^2*P*T≤2*β^2*L*T*(m^2*V+W) := by
    have H := mul_le_mul_of_nonneg_right hp hV.le
    rw [hpV] at H
    have H' := mul_le_mul_of_nonneg_left H (show 0≤2*β^2*m^2*T by positivity)
    have H'' : 0≤2*β^2*L*T*W := by positivity
    nlinarith only [H',H'']
  change β*p*(m^2*V+W)-2*β^2*L*T*(m^2*V+W)≤_
  rw [show β*p*(m^2*V+W)=β*m^2*(p*V)+β*p*W by ring,hpV]
  linarith only [hpot',hYoung,h1]
#print axioms transverse_small_robin_algebra
end RobinFull
