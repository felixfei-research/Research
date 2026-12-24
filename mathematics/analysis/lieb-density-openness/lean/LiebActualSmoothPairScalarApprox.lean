import LiebActualSmoothThetaHBounds

/-! Smooth bounded scalar functions of two actual root graphs admit
the exact approximants required by the physical weak-slot graph
theorem: bounded values, pointwise a.e. convergence, continuous
compact derivative fields, and genuine strong scalar L² derivative
convergence. No approximation of the physical density law is assumed. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_smooth_pair_scalar_approx (r s : ActualPhysicalRootApprox d)
    (A AR AS : ℝ→ℝ→ℝ) (C : ℝ) (hC : 0≤C)
    (hA : ∀ u v,0≤A u v ∧ A u v≤1)
    (hAC : Continuous (fun p:ℝ×ℝ=>A p.1 p.2))
    (hRC : Continuous (fun p:ℝ×ℝ=>AR p.1 p.2))
    (hSC : Continuous (fun p:ℝ×ℝ=>AS p.1 p.2))
    (hB : ∀ u v,|AR u v|≤C ∧ |AS u v|≤C)
    (hDer : ∀ (u v : ℝ→ℝ) (t du dv:ℝ),HasDerivAt u du t→HasDerivAt v dv t→
      HasDerivAt (fun x=>A (u x) (v x)) (AR (u t) (v t)*du+AS (u t) (v t)*dv) t) :
    let q (x:E) := A (r.f x) (s.f x)
    let dq (j:J) x := AR (r.f x) (s.f x)*r.df j x+AS (r.f x) (s.f x)*s.df j x
    Measurable q ∧ (∀ x,0≤q x ∧ q x≤1) ∧ (∀ j,MemLp (dq j) 2) ∧
    ∃ qN : ℕ→E→ℝ,∃ dqN : ℕ→J→E→ℝ,∃ L:ℕ→ℝ,
      (∀ n,Continuous (qN n)) ∧ (∀ n x,0≤qN n x ∧ qN n x≤1) ∧ (∀ n j,Continuous (dqN n j)) ∧
      (∀ n j z t,HasDerivAt (fun a=>qN n (j.insertNth a z)) (dqN n j (j.insertNth t z)) t) ∧
      (∀ n,0≤L n) ∧ (∀ n j x,‖dqN n j x‖≤L n) ∧
      (∀ n j,MemLp (dqN n j) 2) ∧
      (∀ᵐ x ∂volume,Tendsto (fun n=>qN n x) atTop (𝓝 (q x))) ∧
      ∀ j,Tendsto (fun n=>∫ x,(dqN n j x-dq j x)^2) atTop (𝓝 0) := by
  let q x := A (r.f x) (s.f x)
  let dq j x := AR (r.f x) (s.f x)*r.df j x+AS (r.f x) (s.f x)*s.df j x
  let Q n x := A (r.approx n x) (s.approx n x)
  let D n j x := AR (r.approx n x) (s.approx n x)*r.approxJet n j x+
    AS (r.approx n x) (s.approx n x)*s.approxJet n j x
  have hq : Measurable q := hAC.measurable.comp (r.fMeasure.prodMk s.fMeasure)
  have hQ n : Continuous (Q n) := hAC.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))
  have hDc n j : Continuous (D n j) :=
    ((hRC.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))).mul (r.approxJetContinuous n j)).add
    ((hSC.comp ((r.approxContinuous n).prodMk (s.approxContinuous n))).mul (s.approxJetContinuous n j))
  have hDcomp n j : HasCompactSupport (D n j) := by
    have h1 := (r.approxJetCompact n j).mul_left (f:=fun x=>AR (r.approx n x) (s.approx n x))
    have h2 := (s.approxJetCompact n j).mul_left (f:=fun x=>AS (r.approx n x) (s.approx n x))
    exact h1.add h2
  have hDM n j : MemLp (D n j) 2 := (hDc n j).memLp_of_hasCompactSupport (hDcomp n j)
  have hR n : MemLp (r.approx n) 2 := (r.approxContinuous n).memLp_of_hasCompactSupport (r.approxCompact n)
  have hS n : MemLp (s.approx n) 2 := (s.approxContinuous n).memLp_of_hasCompactSupport (s.approxCompact n)
  have hRJ n j : MemLp (r.approxJet n j) 2 := (r.approxJetContinuous n j).memLp_of_hasCompactSupport (r.approxJetCompact n j)
  have hSJ n j : MemLp (s.approxJet n j) 2 := (s.approxJetContinuous n j).memLp_of_hasCompactSupport (s.approxJetCompact n j)
  have hL (n:ℕ) : ∃ L,0≤L ∧ ∀ j x,‖D n j x‖≤L := by
    choose L hL using fun j=>(hDcomp n j).exists_bound_of_continuous (hDc n j)
    refine ⟨∑ j,L j,Finset.sum_nonneg (fun j _=>(norm_nonneg _).trans (hL j 0)),?_⟩
    intro j x
    exact (hL j x).trans (Finset.single_le_sum (s:=Finset.univ) (fun k _=>(norm_nonneg _).trans (hL k 0)) (Finset.mem_univ j))
  choose L hL hLB using hL
  have hMP (A' : ℝ→ℝ→ℝ) (hA'C : Continuous (fun p:ℝ×ℝ=>A' p.1 p.2)) (hA'B : ∀ u v,|A' u v|≤C)
      (u v z:E→ℝ) (hu : Measurable u) (hv : Measurable v) (hz : MemLp z 2) :
      MemLp (fun x=>A' (u x) (v x)*z x) 2 :=
    actual_fixed_real_multiplier_memLp volume _ _ (hA'C.measurable.comp (hu.prodMk hv)).aestronglyMeasurable hz C
      (fun x=>by simpa only [Real.norm_eq_abs] using hA'B (u x) (v x))
  have hDQ j : MemLp (dq j) 2 := (hMP AR hRC (fun u v=>(hB u v).1) r.f s.f (r.df j) r.fMeasure s.fMeasure (r.dfMem j)).add
    (hMP AS hSC (fun u v=>(hB u v).2) r.f s.f (s.df j) r.fMeasure s.fMeasure (s.dfMem j))
  have hDS j : Tendsto (fun n=>∫ x,(D n j x-dq j x)^2) atTop (𝓝 0) := by
    let P n x := AR (r.approx n x) (s.approx n x)*r.approxJet n j x
    let P0 x := AR (r.f x) (s.f x)*r.df j x
    let T n x := AS (r.approx n x) (s.approx n x)*s.approxJet n j x
    let T0 x := AS (r.f x) (s.f x)*s.df j x
    have hp := actual_signed_pair_multiplier_strong volume (fun p=>AR p.1 p.2) hRC C hC (fun p=>(hB p.1 p.2).1)
      r.approx s.approx (fun n=>r.approxJet n j) r.f s.f (r.df j) hR hS (fun n=>hRJ n j) r.fMem s.fMem (r.dfMem j)
      r.approxStrong s.approxStrong (r.approxJetStrong j)
    have ht := actual_signed_pair_multiplier_strong volume (fun p=>AS p.1 p.2) hSC C hC (fun p=>(hB p.1 p.2).2)
      r.approx s.approx (fun n=>s.approxJet n j) r.f s.f (s.df j) hR hS (fun n=>hSJ n j) r.fMem s.fMem (s.dfMem j)
      r.approxStrong s.approxStrong (s.approxJetStrong j)
    have hP n : MemLp (P n) 2 := hMP AR hRC (fun u v=>(hB u v).1) _ _ _
      (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hRJ n j)
    have hT n : MemLp (T n) 2 := hMP AS hSC (fun u v=>(hB u v).2) _ _ _
      (r.approxContinuous n).measurable (s.approxContinuous n).measurable (hSJ n j)
    have hP0 : MemLp P0 2 := hMP AR hRC (fun u v=>(hB u v).1) _ _ _ r.fMeasure s.fMeasure (r.dfMem j)
    have hT0 : MemLp T0 2 := hMP AS hSC (fun u v=>(hB u v).2) _ _ _ r.fMeasure s.fMeasure (s.dfMem j)
    have h := actual_L2_addition_from_strong volume P T P0 T0
      (fun n=>(hP n).aestronglyMeasurable) (fun n=>(hT n).aestronglyMeasurable) hP0.aestronglyMeasurable hT0.aestronglyMeasurable
      (fun n=>(memLp_two_iff_integrable_sq_norm (hP n).aestronglyMeasurable).mp (hP n))
      (fun n=>(memLp_two_iff_integrable_sq_norm (hT n).aestronglyMeasurable).mp (hT n))
      ((memLp_two_iff_integrable_sq_norm hP0.aestronglyMeasurable).mp hP0)
      ((memLp_two_iff_integrable_sq_norm hT0.aestronglyMeasurable).mp hT0)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hp) (by simpa only [Real.norm_eq_abs,sq_abs] using ht)
    simpa only [Real.norm_eq_abs,sq_abs,D,dq,P,P0,T,T0] using h
  have hRI n := (memLp_two_iff_integrable_sq_norm ((hR n).sub r.fMem).aestronglyMeasurable).mp ((hR n).sub r.fMem)
  have hSI n := (memLp_two_iff_integrable_sq_norm ((hS n).sub s.fMem).aestronglyMeasurable).mp ((hS n).sub s.fMem)
  have hr' : Tendsto (fun n=>∫ x,‖r.approx n x-r.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using r.approxStrong
  have hs' : Tendsto (fun n=>∫ x,‖s.approx n x-s.f x‖^2) atTop (𝓝 0) := by simpa only [Real.norm_eq_abs,sq_abs] using s.approxStrong
  obtain ⟨ns,hns,hrPt⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume r.approx r.f hRI hr').exists_seq_tendsto_ae
  obtain ⟨ms,hms,hsPt⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability volume (fun n=>s.approx (ns n)) s.f
    (fun n=>hSI (ns n)) (hs'.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  let ix n := ns (ms n)
  have hi : Tendsto ix atTop atTop := hns.tendsto_atTop.comp hms.tendsto_atTop
  refine ⟨hq,fun x=>hA _ _,hDQ,fun n=>Q (ix n),fun n=>D (ix n),fun n=>L (ix n),
    fun n=>hQ _,fun n x=>hA _ _,fun n j=>hDc _ _,?_,fun n=>hL _,fun n j=>hLB _ j,fun n j=>hDM _ _,?_,?_⟩
  · intro n j z t
    exact hDer _ _ _ _ _ (r.approxDerivative (ix n) j z t) (s.approxDerivative (ix n) j z t)
  · filter_upwards [hrPt,hsPt] with x hx hy
    exact (hAC.tendsto _).comp ((hx.comp hms.tendsto_atTop).prodMk_nhds hy)
  · intro j
    exact (hDS j).comp hi
#print axioms actual_smooth_pair_scalar_approx
end LiebFiniteSpinSewing
