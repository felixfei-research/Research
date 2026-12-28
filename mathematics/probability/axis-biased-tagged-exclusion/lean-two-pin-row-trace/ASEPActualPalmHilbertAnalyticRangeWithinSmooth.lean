import ASEPActualPalmScalarInitialWithinTaylorSmooth
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertAnalyticRangePairFromWithinSmooth (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (h:GlobalCloudL2) (P:ℝ→GlobalCloudL2→GlobalCloudL2)
    (lam:ℝ) (hlam:0<lam)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hRec:∀n, inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm (n+1))=
      (lam:ℂ)*inner ℂ h (actualPalmCylinderIterateLp ρ p V m g hG hm n))
    (hDiff:∀t>0,ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x=>(inner ℂ h (P x (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t))
    (hDer:∀t:ℝ,0<t→∀n:ℕ,∀x∈Set.Icc 0 t,iteratedDerivWithin n (fun y=>(inner ℂ h (P y (actualPalmCylinderLp V g hG))).re) (Set.Icc 0 t) x=
       (inner ℂ h (P x (actualPalmCylinderIterateLp ρ p V m g hG hm n))).re):
    (inner ℂ h (actualPalmCylinderLp V g hG)).re=0:=by
  let u:=actualPalmCylinderLp V g hG
  let U:=actualPalmCylinderIterateLp ρ p V m g hG hm
  let C:ℝ:=26*(∑j:Fin 4,|p j|)
  let K:ℝ:=‖h‖*‖u‖
  let F:ℝ→ℝ:=fun t=>(inner ℂ h (P t u)).re
  let a:ℕ→ℝ:=fun n=>(inner ℂ h (U n)).re
  have hC:0≤C:=by unfold C;positivity
  have hK:0≤K:=by unfold K;positivity
  have hnorm:∀n,∀w:GlobalCloudL2,‖w‖≤‖U n‖→|(inner ℂ h w).re|≤K*C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ):=by
    intro n w hw
    calc
      _≤‖inner ℂ h w‖:=Complex.abs_re_le_norm _
      _≤‖h‖*‖w‖:=norm_inner_le_norm _ _
      _≤‖h‖*‖U n‖:=mul_le_mul_of_nonneg_left hw (norm_nonneg _)
      _≤‖h‖*((C^n*((m+n).factorial:ℝ)/(m.factorial:ℝ))*‖u‖):=
        mul_le_mul_of_nonneg_left (actualPalmCylinderIterateLpFactorialNorm ρ hρ hρ1 p V m g hG hm n) (norm_nonneg _)
      _=_:=by unfold K;ring
  have hzero:a 0=0:=by
    apply actualPalmScalarAnalyticRangeSmooth F a lam hlam m C K hC hK
    · intro n
      unfold a U
      rw [hRec n]
      simp [Complex.mul_re, ←Complex.ofReal_pow, ←Complex.ofReal_natCast, ←Complex.ofReal_div]
    · intro n
      unfold a
      rw [abs_div,abs_of_nonneg (by positivity:0≤(n.factorial:ℝ))]
      apply (div_le_div_of_nonneg_right (hnorm n (U n) le_rfl) (by positivity)).trans_eq
      unfold actualPalmTaylorEnvelope;ring
    · intro t ht _ k
      exact actualPalmScalarInitialWithinTaylorSmooth F t ht a m C K hC hK (hDiff t ht)
        (by intro n; rw [hDer t ht n 0 ⟨le_rfl,ht.le⟩,hP0])
        (by intro n x hx; rw [hDer t ht n x hx]; exact hnorm n _ (hP x hx.1 _)) k
    · intro x hx
      have hI:Set.Icc (0:ℝ) (x+1)∈𝓝 x:=Icc_mem_nhds hx (by linarith)
      exact (hDiff (x+1) (by linarith)).contDiffAt hI
    · intro n x hx
      have hx':0<x+1:=by linarith
      have hI:Set.Icc (0:ℝ) (x+1)∈𝓝 x:=Icc_mem_nhds hx (by linarith)
      have hc:ContDiffAt ℝ (↑(⊤ : ℕ∞)) F x:=(hDiff (x+1) hx').contDiffAt hI
      rw [←iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx') (hc.of_le (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤)))
        (show x∈Set.Icc (0:ℝ) (x+1) from ⟨hx.le,by linarith⟩),hDer (x+1) hx' n x ⟨hx.le,by linarith⟩]
      exact hnorm n _ (hP x hx.le _)
    · intro t ht
      calc
        |F t|≤‖inner ℂ h (P t u)‖:=Complex.abs_re_le_norm _
        _≤‖h‖*‖P t u‖:=norm_inner_le_norm _ _
        _≤K:=mul_le_mul_of_nonneg_left (hP t ht.le u) (norm_nonneg _)
  exact hzero

#print axioms actualPalmHilbertAnalyticRangePairFromWithinSmooth
end
end ASEPTwoPin
