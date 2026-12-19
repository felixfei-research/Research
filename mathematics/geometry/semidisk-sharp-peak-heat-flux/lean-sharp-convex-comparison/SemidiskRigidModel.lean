import SemidiskNormRigidity
import SemidiskApproximation
import Mathlib.Topology.Piecewise

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology

theorem semidiskExtended_continuous {k j : ℝ} (hk : 0<k) (hz : j1 j=0) :
    Continuous (semidiskExtended k j) := by
  classical
  let D := domain (j/k)
  have cR : Continuous radius := by unfold radius; fun_prop
  have hOpen : IsOpen D := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt cR continuous_const)
  have hClosed : IsClosed {p : Point | 0≤p.2 ∧ radius p≤j/k} :=
    (isClosed_le continuous_const continuous_snd).inter (isClosed_le cR continuous_const)
  have hSub : closure D⊆{p : Point | 0≤p.2 ∧ radius p≤j/k} :=
    closure_minimal (fun _ hp=>⟨hp.1.le,hp.2.le⟩) hClosed
  change Continuous (D.piecewise (fun p=>mode k p/normFactor k j) (fun _=>0))
  apply (mode_continuous hk |>.div_const _).piecewise _ continuous_const
  intro p hp
  have hp' : p∈closure D ∧ p∉D := by simpa [frontier,hOpen.interior_eq] using hp
  obtain ⟨hy,hr⟩ := hSub hp'.1
  have he : p.2=0 ∨ radius p=j/k := by
    by_contra h
    apply hp'.2
    push_neg at h
    exact ⟨lt_of_le_of_ne hy h.1.symm,lt_of_le_of_ne hr h.2⟩
  rcases he with he|he
  · have h := mode_boundary_flat k p.1
    have hp0 : (p.1,0)=p := Prod.ext rfl he.symm
    rw [hp0] at h
    rw [h,zero_div]
  · rw [mode_boundary_arc hk hz he,zero_div]

theorem semidiskExtended_mass {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hz : j1 j=0) (hFirst : ∀ t∈Ioo 0 j,0<j1 t) :
    (∫ p,(semidiskExtended k j p)^2)=1 := by
  have hM := (normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)).ne'
  have h (p : Point) : (semidiskExtended k j p)^2 =
      (domain (j/k)).indicator (fun q=>(mode k q)^2/(normFactor k j)^2) p := by
    unfold semidiskExtended
    by_cases hp : p∈domain (j/k) <;> simp [hp,div_pow]
  simp_rw [h]
  rw [integral_indicator (domain_measurable _),integral_div,norm_model_exact hk hj hz,
    div_self (pow_ne_zero _ hM)]

theorem semidiskExtended_pos {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hz : j1 j=0) (hFirst : ∀ t∈Ioo 0 j,0<j1 t) (p : Point) :
    0<semidiskExtended k j p ↔ p∈domain (j/k) := by
  have hM := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  unfold semidiskExtended
  by_cases hp : p∈domain (j/k)
  · rw [indicator_of_mem hp]
    exact iff_of_true (div_pos (mode_positive_of_firstRoot hk hFirst p hp) hM) hp
  · simp [hp]

def spatialToLocal (o n p : Point) : Point :=
  (n.2*(p.1-o.1)-n.1*(p.2-o.2),n.1*(p.1-o.1)+n.2*(p.2-o.2))

def localToSpatial (o n p : Point) : Point :=
  (o.1+n.2*p.1+n.1*p.2,o.2-n.1*p.1+n.2*p.2)

theorem to_from_spatial_inverse (o n p : Point) (hn : n.1^2+n.2^2=1) :
    spatialToLocal o n (localToSpatial o n p)=p := by
  apply Prod.ext <;> dsimp [spatialToLocal,localToSpatial]
  · linear_combination p.1*hn
  · linear_combination p.2*hn

theorem from_to_spatial_inverse (o n p : Point) (hn : n.1^2+n.2^2=1) :
    localToSpatial o n (spatialToLocal o n p)=p := by
  apply Prod.ext <;> dsimp [spatialToLocal,localToSpatial]
  · linear_combination (p.1-o.1)*hn
  · linear_combination (p.2-o.2)*hn

def rigidMode (k j : ℝ) (o n : Point) (p : Point) :=
  semidiskExtended k j (spatialToLocal o n p)

theorem rigidMode_conv {k j : ℝ} (hk : 0<k) (hz : j1 j=0)
    {o n : ℕ→Point} {o₀ n₀ : Point}
    (ho : Tendsto o atTop (𝓝 o₀)) (hn : Tendsto n atTop (𝓝 n₀)) (p : Point) :
    Tendsto (fun i=>rigidMode k j (o i) (n i) p) atTop (𝓝 (rigidMode k j o₀ n₀ p)) := by
  have hCont : Continuous (fun s : Point×Point=> spatialToLocal s.1 s.2 p) := by
    unfold spatialToLocal; fun_prop
  exact (semidiskExtended_continuous hk hz).continuousAt.tendsto.comp
    (hCont.continuousAt.tendsto.comp (ho.prodMk_nhds hn))

#print axioms rigidMode_conv
end SemidiskModel

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology

theorem semidiskExtended_global_bound {k j : ℝ} (hk : 0<k) (hj : 0≤j) (hM : 0<normFactor k j)
    (p : Point) :
    |semidiskExtended k j p|≤k*(j/k)/(2*normFactor k j) := by
  unfold semidiskExtended
  by_cases hp : p∈domain (j/k)
  · have hr := radius_pos_of_y_pos hp.1
    rw [indicator_of_mem hp,abs_div,abs_of_pos hM,mode,if_neg hr.ne',abs_div,abs_of_pos hr,abs_mul,
      abs_of_pos hp.1]
    have hB := j1_abs_le_half_mul (mul_nonneg hk.le hr.le)
    have hY : p.2≤radius p := by
      unfold radius
      exact (Real.le_sqrt hp.1.le (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))).2 (by nlinarith [sq_nonneg p.1])
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul hB hY hp.1.le (by positivity)) hr.le) hM.le).trans ?_
    rw [show k*radius p/2*radius p/radius p=k*radius p/2 by field_simp]
    calc
      _ ≤ (k*(j/k)/2)/normFactor k j := by gcongr; exact hp.2.le
      _ = _ := by ring
  · rw [indicator_of_notMem hp,abs_zero]
    positivity

theorem rigidMode_mass {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hz : j1 j=0) (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (o n : Point) (hMP : MeasurePreserving (spatialToLocal o n) volume volume) :
    (∫ p,(rigidMode k j o n p)^2)=1 := by
  rw [← semidiskExtended_mass hk hj hz hFirst]
  have HH : AEStronglyMeasurable (fun p=>(semidiskExtended k j p)^2)
      (Measure.map (spatialToLocal o n) volume) :=
    ((semidiskExtended_continuous hk hz).pow 2).aestronglyMeasurable
  have H := integral_map hMP.measurable.aemeasurable HH
  rw [hMP.map_eq] at H
  exact H.symm

theorem rigidMode_overlap_continuity
    (U : Point→ℝ) (hU : Continuous U) (iU : Integrable U)
    {k j : ℝ} (hk : 0<k) (hj : 0<j) (hz : j1 j=0)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    {o n : ℕ→Point} {o₀ n₀ : Point}
    (ho : Tendsto o atTop (𝓝 o₀)) (hn : Tendsto n atTop (𝓝 n₀)) :
    Tendsto (fun i=>∫ p,U p*rigidMode k j (o i) (n i) p) atTop
      (𝓝 (∫ p,U p*rigidMode k j o₀ n₀ p)) := by
  let B := k*(j/k)/(2*normFactor k j)
  have hm := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hz hFirst)
  have hc (p q : Point) : Continuous (rigidMode k j p q) := by
    unfold rigidMode
    refine (semidiskExtended_continuous hk hz).comp ?_
    unfold spatialToLocal
    fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (fun p=>B*|U p|)
  · exact Eventually.of_forall fun i=>(hU.mul (hc _ _)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro i
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (semidiskExtended_global_bound hk hj.le hm _) (abs_nonneg _)
  · exact iU.abs.const_mul B
  · exact ae_of_all _ fun p => tendsto_const_nhds.mul (rigidMode_conv hk hz ho hn p)

#print axioms rigidMode_overlap_continuity
end SemidiskModel
