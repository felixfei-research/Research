import BGKClock
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace BGKEnergyOrbit
open Filter Set
open scoped Topology

def well (H : ℝ → ℝ) := fun y => -(clock H y)
def normalizedWell (H : ℝ → ℝ) (k y : ℝ) : ℝ :=
  if y=0 then 1 else (2/k^2)*(well H y/y^2)
def energyCoord (H : ℝ → ℝ) (k y : ℝ) : ℝ :=
  y * Real.sqrt (normalizedWell H k y)

theorem well_limit {H : ℝ → ℝ} {k : ℝ} (hc : Continuous H)
    (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    Tendsto (fun y => well H y/y^2) (𝓝[≠] 0) (𝓝 (k^2/2)) := by
  have dV (y : ℝ) : HasDerivAt (well H) (-H y) y := (clock_derivative hc y).neg
  have dY (y : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*y) y := by
    simpa using (hasDerivAt_id y).pow 2
  have hv : well H 0=0 := by simp [well,clock]
  have Hv : Tendsto (well H) (𝓝[≠] 0) (𝓝 0) :=
    by simpa only [hv] using ((dV 0).continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (well H) (𝓝[≠] (0:ℝ)) _)
  have Hy : Tendsto (fun y : ℝ => y^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0)] using ((dY 0).continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (fun y : ℝ => y^2) (𝓝[≠] (0:ℝ)) _)
  have Hr : Tendsto (fun y => H y/y) (𝓝[≠] 0) (𝓝 (-(k^2))) := by
    simpa [slope,h0,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero
  have HT : Tendsto (fun y => -(H y/y)/2) (𝓝[≠] 0) (𝓝 (k^2/2)) := by
    simpa using Hr.neg.div_const 2
  have hn : ∀ᶠ x : ℝ in 𝓝[≠] 0, 2*x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with x hx
    exact mul_ne_zero (by norm_num) (by simpa using hx)
  refine HasDerivAt.lhopital_zero_nhdsNE (.of_forall dV) (.of_forall dY) hn Hv Hy ?_
  apply HT.congr'
  exact .of_forall (fun x => by simp only [← neg_div,div_div,mul_comm x])

theorem normalized_continuousAt_zero {H : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    ContinuousAt (normalizedWell H k) 0 := by
  have ht := (well_limit hc h0 hd).const_mul (2/k^2)
  have key : (2/k^2)*(k^2/2)=1 := by field_simp
  rw [key] at ht
  have hp : Tendsto (normalizedWell H k) (𝓝[≠] 0) (𝓝 1) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with x hx
    simp [normalizedWell,show x≠0 by simpa using hx]
  have he : normalizedWell H k 0=1 := by simp [normalizedWell]
  rw [ContinuousAt,he,← nhdsWithin_compl_singleton_sup_pure (a:=(0:ℝ)),tendsto_sup]
  exact ⟨hp,by simpa [he] using (tendsto_pure_nhds (f := normalizedWell H k) (a := (0:ℝ)))⟩

theorem energyCoord_zero {H : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    HasDerivAt (energyCoord H k) 1 0 := by
  have T := (normalized_continuousAt_zero hk hc h0 hd).sqrt.continuousWithinAt (s:={0}ᶜ)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (show Tendsto (fun x => Real.sqrt (normalizedWell H k x)) (𝓝[≠] 0) (𝓝 1)
    by exact (show Tendsto _ _ (𝓝 (Real.sqrt (normalizedWell H k 0))) from T) |> fun h => by simpa [normalizedWell] using h).congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with x hx
  have h : x≠0 := by simpa using hx
  simp [energyCoord,h]
end BGKEnergyOrbit

namespace BGKEnergyOrbit
open Filter Set
open scoped Topology

def energyJac (H : ℝ → ℝ) (k y : ℝ) : ℝ :=
  if y=0 then 1 else -(H y/y)/(k^2*Real.sqrt (normalizedWell H k y))

theorem energyJac_continuousAt_zero {H : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    ContinuousAt (energyJac H k) 0 := by
  have Hr : Tendsto (fun y => H y/y) (𝓝[≠] 0) (𝓝 (-(k^2))) := by
    simpa [slope,h0,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero
  have T : Tendsto (fun x => Real.sqrt (normalizedWell H k x)) (𝓝[≠] 0) (𝓝 1) := by
    have X := (normalized_continuousAt_zero hk hc h0 hd).sqrt
    simpa [normalizedWell] using (X.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x => Real.sqrt (normalizedWell H k x)) (𝓝[≠] 0) _)
  have ht := Hr.neg.div (T.const_mul (k^2)) (by positivity : k^2*1≠0)
  have hp : Tendsto (energyJac H k) (𝓝[≠] 0) (𝓝 1) := by
    simp only [neg_neg,mul_one,div_self (pow_ne_zero _ hk.ne')] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:={0}ᶜ)] with x hx
    simp [energyJac,show x≠0 by simpa using hx]
  have he : energyJac H k 0=1 := by simp [energyJac]
  rw [ContinuousAt,he,← nhdsNE_sup_pure (a:=(0:ℝ)),tendsto_sup]
  exact ⟨hp,by simpa [he] using (tendsto_pure_nhds (f := energyJac H k) (a := (0:ℝ)))⟩

theorem energyCoord_derivative {H : ℝ → ℝ} {k : ℝ} (hk : 0<k)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0)
    {y : ℝ} (hy : 0<normalizedWell H k y) :
    HasDerivAt (energyCoord H k) (energyJac H k y) y := by
  by_cases hy0 : y=0
  · subst y
    simpa only [energyJac,if_pos rfl] using energyCoord_zero hk hc h0 hd
  let N := fun x : ℝ => (2/k^2)*(well H x/x^2)
  have hNy : N y = normalizedWell H k y := by simp [N,normalizedWell,hy0]
  have hN (x : ℝ) : x≠0 → HasDerivAt N
      ((2/k^2)*((-H x)*x^2-well H x*(2*x))/(x^2)^2) x := by
    intro hx
    have dV := (clock_derivative hc x).neg
    have dY : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by simpa using (hasDerivAt_id x).pow 2
    convert (dV.div dY (pow_ne_zero 2 hx)).const_mul (2/k^2) using 1
    simp only [well,Pi.neg_apply]
    ring
  have hν := hN y hy0
  have heq : (fun x => x*Real.sqrt (N x)) =ᶠ[𝓝 y] energyCoord H k := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with x hx
    simp [energyCoord,normalizedWell,N,hx]
  have D := ((hasDerivAt_id y).mul (hν.sqrt (hNy ▸ hy).ne')).congr_of_eventuallyEq heq.symm
  have sq := Real.sq_sqrt (hNy ▸ hy.le)
  have hnz := (Real.sqrt_pos.2 (hNy ▸ hy)).ne'
  suffices HH :
      Real.sqrt (N y) + y * (((2/k^2)*((-H y)*y^2-well H y*(2*y))/(y^2)^2)/(2*Real.sqrt (N y))) =
      energyJac H k y by
    rw [←HH]; simpa only [id_eq,one_mul] using D
  rw [energyJac,if_neg hy0,←hNy]
  field_simp
  
  have W : k^2*y^2*(Real.sqrt (N y))^2=2*well H y := by
    rw [sq]; dsimp [N]
    field_simp
  linear_combination (norm := ring) W
end BGKEnergyOrbit
