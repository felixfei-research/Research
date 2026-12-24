import LiebActualStrongToDistributional

/-! Distributional weak derivatives are unique as L² classes.
Thus the actual smooth-test H¹ graph does not introduce extra jet
data: the wave L² class determines every weak derivative. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d H

theorem actual_mollify_ae_congr (v v':X→H) (h:v=ᵐ[volume]v') (r:ℝ) (hr:0<r) :
    actualMollify r hr v=actualMollify r hr v' := by
  funext x
  unfold actualMollify
  rw [convolution_lsmul_swap,convolution_lsmul_swap]
  exact integral_congr_ae (h.mono fun y hy=>by dsimp; rw [hy])

theorem actual_weak_jet_unique (v v':X→H) (w w':I→X→H)
    (hv:MemLp v 2) (hv':MemLp v' 2) (hw:∀ i,MemLp (w i) 2) (hw':∀ i,MemLp (w' i) 2)
    (hvv:v=ᵐ[volume]v') (h1:ActualDistributionalConfigurationPair v w) (h2:ActualDistributionalConfigurationPair v' w') :
    ∀ i,w i=ᵐ[volume]w' i := by
  intro i
  let r (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr n:0<r n:=by unfold r;positivity
  have hT:Tendsto r atTop (𝓝 0):=by
    simpa only [r,←one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hB n:r n≤1:=inv_le_one_of_one_le₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  let A n:=actualMollify (r n) (hr n) (w i)
  let B n:=actualMollify (r n) (hr n) (w' i)
  have hAB n:A n=B n:=by
    funext x
    calc
      _=fderiv ℝ (actualMollify (r n) (hr n) v) x (actualParticleCoordinateDirection i.1 i.2):=
        (actual_mollify_weak_derivative v w hv hw h1 (r n) (hr n) x i).symm
      _=fderiv ℝ (actualMollify (r n) (hr n) v') x (actualParticleCoordinateDirection i.1 i.2):=by
        rw [actual_mollify_ae_congr v v' hvv]
      _=B n x:=actual_mollify_weak_derivative v' w' hv' hw' h2 (r n) (hr n) x i
  have hAm n:MemLp (A n) 2:=(actual_mollify_arbitrary_L2_contraction (w i) (hw i) (r n) (hr n)).1
  have hBm n:MemLp (B n) 2:=(actual_mollify_arbitrary_L2_contraction (w' i) (hw' i) (r n) (hr n)).1
  have hAS:=actual_toLp_strong_from_squared_integral volume A (w i) hAm (hw i)
    (actual_mollify_arbitrary_L2_strong (w i) (hw i) r hr hT 1 (by norm_num) hB)
  have hBS:=actual_toLp_strong_from_squared_integral volume B (w' i) hBm (hw' i)
    (actual_mollify_arbitrary_L2_strong (w' i) (hw' i) r hr hT 1 (by norm_num) hB)
  have hE n:(hAm n).toLp (A n)=(hBm n).toLp (B n):=by
    apply Lp.ext
    filter_upwards [(hAm n).coeFn_toLp,(hBm n).coeFn_toLp] with x hx hy
    rw [hx,hy,hAB n]
  have heq:(hw i).toLp (w i)=(hw' i).toLp (w' i):=
    tendsto_nhds_unique hAS (by simpa only [hE] using hBS)
  filter_upwards [(hw i).coeFn_toLp,(hw' i).coeFn_toLp] with x hx hy
  rw [←hx,←hy,heq]

theorem actual_H1_wave_projection_injective (Ω:Set X) :
    Function.Injective (fun z: {z:Z // z∈actualH1ZeroSet (H:=H) Ω}=>z.1.1) := by
  intro z z' h
  apply Subtype.ext
  apply Prod.ext h
  have hz:=actual_smooth_completion_distributional Ω _ _
    ((actual_H1_zero_iff_smooth_dirichlet_graph Ω z.1).mp z.2)
  have hz':=actual_smooth_completion_distributional Ω _ _
    ((actual_H1_zero_iff_smooth_dirichlet_graph Ω z'.1).mp z'.2)
  funext i
  apply Lp.ext
  have hv:(fun x=>z.1.1 x)=ᵐ[volume](fun x=>z'.1.1 x):=by
    change z.1.1=z'.1.1 at h
    rw [h]
  exact actual_weak_jet_unique _ _ _ _ (Lp.memLp z.1.1) (Lp.memLp z'.1.1)
    (fun j=>Lp.memLp (z.1.2 j)) (fun j=>Lp.memLp (z'.1.2 j)) hv hz hz' i

#print axioms actual_mollify_ae_congr
#print axioms actual_weak_jet_unique
#print axioms actual_H1_wave_projection_injective
end LiebFiniteSpinSewing
