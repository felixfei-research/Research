import BGKPotential
import BGKOscillator

noncomputable section
namespace BGKEnergyOrbit
open Set Filter MeasureTheory
open scoped Topology

theorem well_chart_core {H : ℝ → ℝ} {k r₀ : ℝ} (hk : 0<k) (hr₀ : 0<r₀)
    (hc : Continuous H) (h0 : H 0=0) (hd : HasDerivAt H (-(k^2)) 0) :
    ∃ r, 0<r ∧ r<r₀ ∧ ∃ e : ℝ ≃o ℝ, e 0=0 ∧
      (∀ x ∈ Icc (-r) r, e x=energyCoord H k x) ∧
      ∃ J : ℝ → ℝ, Continuous J ∧ (∀ x, 0<J x) ∧
        (∀ z, HasDerivAt e.symm (J z) z) ∧
        ∀ z, e.symm z ∈ Icc (-r) r → H (e.symm z)=-(k^2*z)/J z := by
  have n0 : normalizedWell H k 0=1 := by simp [normalizedWell]
  have j0 : energyJac H k 0=1 := by simp [energyJac]
  have hn := normalized_continuousAt_zero hk hc h0 hd
  have hj := energyJac_continuousAt_zero hk hc h0 hd
  have heve : ∀ᶠ x in 𝓝 (0:ℝ), 0<normalizedWell H k x ∧ (1/2:ℝ)<energyJac H k x :=
    (hn.eventually (by rw [n0]; exact Ioi_mem_nhds (by norm_num) : ∀ᶠ x in 𝓝 (normalizedWell H k 0), 0<x)).and
    (hj.eventually (by simp [j0]; exact Ioi_mem_nhds (by norm_num) :
      ∀ᶠ x in 𝓝 (energyJac H k 0), (1/2:ℝ)<x))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp heve
  let r := min δ r₀/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrδ : r<δ := by
    dsimp [r]
    linarith [min_le_left δ r₀]
  have hrr : r<r₀ := by
    dsimp [r]
    linarith [min_le_right δ r₀]
  have hloc (x : ℝ) (hx : x ∈ Icc (-r) r) :
      0<normalizedWell H k x ∧ (1/2:ℝ)<energyJac H k x := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt hrδ
  have hjc : ContinuousOn (energyJac H k) (Icc (-r) r) := by
    intro x hx
    by_cases hz : x=0
    · subst x
      exact hj.continuousWithinAt
    have Hc : ContinuousAt (well H) x := ((clock_derivative hc x).neg).continuousAt
    have en : normalizedWell H k =ᶠ[𝓝 x] fun y => (2/k^2)*(well H y/y^2) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [normalizedWell,hw]
    have Hj : ContinuousAt (normalizedWell H k) x := by
      have hc' : ContinuousAt (fun y => (2/k^2)*(well H y/y^2)) x :=
        (Hc.div (continuousAt_id.pow 2) (pow_ne_zero 2 hz)).const_mul _
      have T : Tendsto (fun y => (2/k^2)*(well H y/y^2)) (𝓝 x) (𝓝 (normalizedWell H k x)) := by
        simpa [normalizedWell,hz] using hc'
      exact T.congr' en.symm
    have Du : ContinuousAt (fun y => -(H y/y)/(k^2*Real.sqrt (normalizedWell H k y))) x :=
      ((hc.continuousAt.div continuousAt_id hz).neg.div (Hj.sqrt.const_mul _)
        (mul_ne_zero (pow_ne_zero 2 hk.ne') (Real.sqrt_pos.2 (hloc x hx).1).ne'))
    have eqj : (fun y => -(H y/y)/(k^2*Real.sqrt (normalizedWell H k y))) =ᶠ[𝓝 x]
        energyJac H k := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [energyJac,hw]
    exact (ContinuousAt.congr Du eqj).continuousWithinAt
  let cap := fun x : ℝ => max (-r) (min r x)
  have hcap (x) : cap x ∈ Icc (-r) r :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hcapid {x} (hx : x ∈ Icc (-r) r) : cap x=x := by
    simp [cap,min_eq_right hx.2,max_eq_right hx.1]
  let u := fun x => energyJac H k (cap x)
  have hu : Continuous u := hjc.comp_continuous (by dsimp [cap]; fun_prop) hcap
  have hu0 (x) : (1/2:ℝ)≤u x := (hloc _ (hcap x)).2.le
  obtain ⟨e,he,hed⟩ := clock_inverse (by norm_num : (0:ℝ)<1/2) hu hu0
  have he0 : e 0=0 := by simp [he,clock]
  have hcoord (x) (hx : x ∈ Icc (-r) r) : e x=energyCoord H k x := by
    have hder (y) (hy : y∈ Icc (-r) r) : HasDerivAt (energyCoord H k) (u y) y := by
      simpa [u,hcapid hy] using energyCoord_derivative hk hc h0 hd (hloc y hy).1
    have Hxy : uIcc (0:ℝ) x ⊆ Icc (-r) r :=
      (OrdConnected.uIcc_subset (ordConnected_Icc) ⟨by linarith,hr.le⟩ hx)
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hder y (Hxy hy)) (hu.intervalIntegrable 0 x)
    rw [he,clock,H]
    simp [energyCoord]
  let J := fun z => 1/u (e.symm z)
  have hJpos (z) : 0<J z := one_div_pos.mpr ((by norm_num : (0:ℝ)<1/2).trans_le (hu0 _))
  refine ⟨r,hr,hrr,e,he0,hcoord,J,?_ ,hJpos,hed,?_⟩
  · exact continuous_const.div (hu.comp e.symm.continuous) (fun z => (by linarith [hu0 (e.symm z)]))
  · intro z hz
    let y := e.symm z
    change H y = -(k^2*z)/J z
    have hz' : energyCoord H k y=z := (hcoord y hz).symm.trans (e.apply_symm_apply z)
    have hUy : u y=energyJac H k y := by unfold u; rw [hcapid (show y ∈ Icc (-r) r from hz)]
    change H y = -(k^2*z)/(1/u y)
    rw [hUy,←hz']
    by_cases hy : y=0
    · rw [hy,h0]
      simp [energyCoord]
    · simp only [energyJac,if_neg hy,energyCoord]
      have hp : Real.sqrt (normalizedWell H k y) ≠ 0 := (Real.sqrt_pos.2 (hloc y hz).1).ne'
      field_simp
      <;> ring
end BGKEnergyOrbit
