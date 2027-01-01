import RobinPotentialLocalization
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1100000
theorem potential_radius_tail {V : ℝ→ℝ} {m x : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (hR : 0<potentialRadius V m) (hV : ConvexOn ℝ (Ioo (0:ℝ) 1) V) (h0 : V m=0)
    (hx : x∈Ioo (0:ℝ) 1) (hX : 2*potentialRadius V m≤ |x-m|) :
    |x-m|/(8*potentialRadius V m)≤(potentialRadius V m)^2*V x := by
  let r:=potentialRadius V m
  have hd : 0< |x-m| :=(by linarith : 0<2*r).trans_le hX
  let a:=2*r/|x-m|
  have ha : 0<a:=div_pos (by positivity) hd
  have ha1 : a≤1:=(div_le_one hd).mpr hX
  let y:=(1-a)*m+a*x
  have hy : y∈Ioo (0:ℝ) 1:=hV.1 hm hx (sub_nonneg.mpr ha1) ha.le (by ring)
  have he : y-m=a*(x-m):=by dsimp [y];ring
  have hD : |y-m|=2*r := by
    rw [he,abs_mul,abs_of_pos ha]
    dsimp [a];field_simp
  have hQ:=potential_radius_outside hm hy (show r< |y-m| by rw [hD];linarith)
  have hQ' : 1<4*r^2*V y:=by rw [hD] at hQ; nlinarith
  have hE:=hV.2 hm hx (sub_nonneg.mpr ha1) ha.le (show 1-a+a=1 by ring)
  simp only [smul_eq_mul] at hE
  change V y≤(1-a)*V m+a*V x at hE
  rw [h0,mul_zero,zero_add] at hE
  have hL := (mul_le_mul_of_nonneg_left hE (show 0≤4*r^2 by positivity))
  have hG : 1<4*r^2*(a*V x):=hQ'.trans_le hL
  apply (div_le_iff₀ (show 0<8*r by positivity)).mpr
  dsimp [a] at hG
  have HH:=(lt_div_iff₀ hd).mp (show 1<(4*r^2*(2*r*V x))/|x-m| by convert hG using 1;ring)
  nlinarith
#print axioms potential_radius_tail
end RobinFull
