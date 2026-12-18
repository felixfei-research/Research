import CircumradiusPerimeter
import Mathlib.Algebra.Field.Periodic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def planeDirection (θ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ⟩

theorem norm_planeDirection (θ : ℝ) : ‖planeDirection θ‖=1 := by
  have h : ‖planeDirection θ‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ=1
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using h)

theorem planarProjection_planeDirection (θ α : ℝ) :
    planarProjection θ (planeDirection α)=Real.cos (θ-α) := by
  rw [planarProjection_apply,Real.cos_sub]
  rfl

theorem planeDirection_mul (α β : ℝ) :
    planeDirection α*planeDirection β=planeDirection (α+β) := by
  apply Complex.ext
  · change Real.cos α*Real.cos β-Real.sin α*Real.sin β=Real.cos (α+β)
    rw [Real.cos_add]
  · change Real.cos α*Real.sin β+Real.sin α*Real.cos β=Real.sin (α+β)
    rw [Real.sin_add]
    ring

theorem planeDirection_zero : planeDirection 0=1 := by
  apply Complex.ext <;> simp [planeDirection]

theorem planeDirection_pi : planeDirection Real.pi = -1 := by
  apply Complex.ext <;> simp [planeDirection]

theorem norm_planeDirection_sub_sq (α β : ℝ) :
    ‖planeDirection α-planeDirection β‖^2=2-2*Real.cos (α-β) := by
  rw [Complex.sq_norm,Complex.normSq_apply,Real.cos_sub]
  change (Real.cos α-Real.cos β)*(Real.cos α-Real.cos β)+
    (Real.sin α-Real.sin β)*(Real.sin α-Real.sin β) = _
  nlinarith only [Real.sin_sq_add_cos_sq α,Real.sin_sq_add_cos_sq β]

def reuleauxTop (D : ℝ) : ℂ := D • planeDirection (Real.pi/3)

def reuleauxBody (D : ℝ) : Set ℂ :=
  closedBall 0 D ∩ closedBall (D:ℂ) D ∩ closedBall (reuleauxTop D) D

theorem reuleaux_generators (D : ℝ) (hD : 0<D) :
    (0:ℂ)∈reuleauxBody D ∧ (D:ℂ)∈reuleauxBody D ∧ reuleauxTop D∈reuleauxBody D ∧
      ‖(D:ℂ)-reuleauxTop D‖=D ∧ ‖reuleauxTop D‖=D := by
  have he : ‖(D:ℂ)-reuleauxTop D‖=D := by
    have hn : ‖planeDirection 0-planeDirection (Real.pi/3)‖=1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
      rw [norm_planeDirection_sub_sq,zero_sub,Real.cos_neg,Real.cos_pi_div_three]
      norm_num
    have H : (D:ℂ)-reuleauxTop D = D • (planeDirection 0-planeDirection (Real.pi/3)) := by
      rw [reuleauxTop,planeDirection_zero,smul_sub]
      simp
    rw [H,norm_smul,Real.norm_eq_abs,abs_of_pos hD,hn,mul_one]
  have htop : ‖reuleauxTop D‖=D := by
    rw [reuleauxTop,norm_smul,Real.norm_eq_abs,abs_of_pos hD,norm_planeDirection,mul_one]
  have hD' : ‖(D:ℂ)‖=D := by simp [abs_of_pos hD]
  refine ⟨?_,?_,?_,he,htop⟩
  · simp [reuleauxBody,mem_closedBall,dist_eq_norm,abs_of_pos hD,htop,hD.le]
  · simp [reuleauxBody,mem_closedBall,dist_eq_norm,abs_of_pos hD,he,hD.le]
  · simp [reuleauxBody,mem_closedBall,dist_eq_norm,htop,norm_sub_rev (reuleauxTop D),he,hD.le]

theorem reuleaux_projection_nonnegative_from_adjacent_disk (D α : ℝ) (hD : 0<D)
    (z : ℂ) (hz : z∈closedBall (D • planeDirection α) D) :
    0≤planarProjection α z := by
  have he : ‖z-D • planeDirection α‖^2≤D^2 :=
    (sq_le_sq₀ (norm_nonneg _) hD.le).mpr (by simpa [dist_eq_norm] using hz)
  have hId : ‖z-D • planeDirection α‖^2=
      ‖z‖^2-2*D*planarProjection α z+D^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,planarProjection_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,planeDirection]
    nlinarith only [congrArg (fun w=>D^2*w) (Real.sin_sq_add_cos_sq α)]
  rw [hId] at he
  by_contra! hp
  have hh := mul_neg_of_pos_of_neg hD hp
  nlinarith only [he,sq_nonneg ‖z‖,hh]

theorem reuleaux_projection_nonnegative_on_first_cone (D θ : ℝ) (hD : 0<D)
    (hθ : θ∈Icc 0 (Real.pi/3)) (z : ℂ) (hz : z∈reuleauxBody D) : 0≤planarProjection θ z := by
  let α := Real.pi/3
  have hα : 0<α := by positivity
  have hs : 0<Real.sin α := Real.sin_pos_of_mem_Ioo ⟨hα,by dsimp [α]; linarith only [Real.pi_pos]⟩
  have h1 := reuleaux_projection_nonnegative_from_adjacent_disk D 0 hD z (by
    rw [planeDirection_zero,show D • (1:ℂ)=(D:ℂ) by simp]
    exact hz.1.2)
  have h2 := reuleaux_projection_nonnegative_from_adjacent_disk D α hD z hz.2
  have hcoef1 : 0≤Real.sin (α-θ)/Real.sin α :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2)
      (by dsimp [α]; linarith only [hθ.1,Real.pi_pos])) hs.le
  have hcoef2 : 0≤Real.sin θ/Real.sin α :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (by linarith only [hθ.2,Real.pi_pos])) hs.le
  have hEq : planarProjection θ z =
      (Real.sin (α-θ)/Real.sin α)*planarProjection 0 z+
      (Real.sin θ/Real.sin α)*planarProjection α z := by
    simp only [planarProjection_apply,Real.sin_sub,Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero]
    field_simp [ne_of_gt hs] <;> ring
  rw [hEq]
  positivity

theorem reuleaux_radial_support_on_first_cone (D θ : ℝ) (hD : 0<D)
    (hθ : θ∈Icc 0 (Real.pi/3)) :
    D • planeDirection θ∈reuleauxBody D := by
  have hRad : ‖D • planeDirection θ‖=D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hD,norm_planeDirection,mul_one]
  have hTwo (α : ℝ) (ha : α∈Icc 0 (Real.pi/3)) :
      ‖D • planeDirection θ-D • planeDirection α‖≤D := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
    apply mul_le_of_le_one_right hD.le
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
    rw [norm_planeDirection_sub_sq]
    have habs : |θ-α|≤Real.pi/3 := abs_le.mpr ⟨by linarith only [ha.2,hθ.1],by linarith only [hθ.2,ha.1]⟩
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos] : Real.pi/3≤Real.pi) habs
    rw [Real.cos_pi_div_three,Real.cos_abs] at hcos
    linarith only [hcos]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [mem_closedBall,dist_eq_norm,abs_of_pos hD,norm_planeDirection]
  · simpa [mem_closedBall,dist_eq_norm,planeDirection_zero] using hTwo 0 ⟨le_rfl,by positivity⟩
  · simpa [mem_closedBall,dist_eq_norm,reuleauxTop] using hTwo (Real.pi/3) ⟨by positivity,le_rfl⟩

theorem reuleaux_width_on_first_cone (D θ : ℝ) (hD : 0<D)
    (hθ : θ∈Icc 0 (Real.pi/3)) : planarWidth (reuleauxBody D) θ=D := by
  let K := reuleauxBody D
  have hK : IsCompact K := ((isCompact_closedBall 0 D).inter_right isClosed_closedBall).inter_right isClosed_closedBall
  have h0 : (0:ℂ)∈K := (reuleaux_generators D hD).1
  let f := planarProjection θ
  have hC := hK.image f.continuous
  have hN : (f '' K).Nonempty := ⟨_,mem_image_of_mem f h0⟩
  have hInf : sInf (f '' K)=0 := by
    apply le_antisymm
    · have hz : (0:ℝ)∈f '' K := ⟨0,h0,map_zero _⟩
      exact csInf_le hC.bddBelow hz
    · apply le_csInf hN
      rintro _ ⟨z,hz,rfl⟩
      exact reuleaux_projection_nonnegative_on_first_cone D θ hD hθ z hz
  have hSup : sSup (f '' K)=D := by
    apply le_antisymm
    · apply csSup_le hN
      rintro _ ⟨z,hz,rfl⟩
      change planarProjection θ z≤D
      rw [planarProjection_cos_arg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)).trans (by
        simpa [dist_eq_norm] using hz.1.1)
    · have hv : D∈f '' K := by
        refine ⟨_,reuleaux_radial_support_on_first_cone D θ hD hθ,?_⟩
        change planarProjection θ (D • planeDirection θ)=D
        rw [map_smul,planarProjection_planeDirection,sub_self,Real.cos_zero]
        simp
      exact le_csSup hC.bddAbove hv
  unfold planarWidth
  rw [show planarProjection θ=f from rfl,hSup,hInf,sub_zero]

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def thirdTurn : ℂ := planeDirection (2*Real.pi/3)

def reuleauxCycle (D : ℝ) (z : ℂ) : ℂ := (D:ℂ)+thirdTurn*z

theorem norm_thirdTurn : ‖thirdTurn‖=1 := norm_planeDirection _

theorem reuleauxCycle_dist (D : ℝ) (z w : ℂ) :
    dist (reuleauxCycle D z) (reuleauxCycle D w)=dist z w := by
  simp only [dist_eq_norm,reuleauxCycle,add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_thirdTurn,one_mul]

theorem reuleauxCycle_surjective (D : ℝ) : Function.Surjective (reuleauxCycle D) := by
  intro z
  have hn : thirdTurn≠0 := norm_ne_zero_iff.mp (by rw [norm_thirdTurn]; norm_num)
  exact ⟨(z-(D:ℂ))/thirdTurn,by unfold reuleauxCycle; field_simp [hn] <;> ring⟩

theorem reuleauxCycle_generators (D : ℝ) :
    reuleauxCycle D 0=(D:ℂ) ∧ reuleauxCycle D (D:ℂ)=reuleauxTop D ∧
      reuleauxCycle D (reuleauxTop D)=0 := by
  have hc : Real.cos (2*Real.pi/3)= -(Real.cos (Real.pi/3)) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub]
  have hs : Real.sin (2*Real.pi/3)=Real.sin (Real.pi/3) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.sin_pi_sub]
  have he : (1:ℂ)+thirdTurn=planeDirection (Real.pi/3) := by
    apply Complex.ext
    · change 1+Real.cos (2*Real.pi/3)=Real.cos (Real.pi/3)
      rw [hc,Real.cos_pi_div_three]
      norm_num
    · change 0+Real.sin (2*Real.pi/3)=Real.sin (Real.pi/3)
      simp [hs]
  refine ⟨by simp [reuleauxCycle],?_,?_⟩
  · unfold reuleauxCycle reuleauxTop
    rw [Complex.real_smul,← he,mul_add,mul_one]
    ring
  · unfold reuleauxCycle reuleauxTop
    rw [Complex.real_smul,← mul_assoc,mul_comm thirdTurn (D:ℂ),mul_assoc,
      show thirdTurn*planeDirection (Real.pi/3)=(-1:ℂ) by
        unfold thirdTurn
        rw [planeDirection_mul,show 2*Real.pi/3+Real.pi/3=Real.pi by ring,planeDirection_pi]]
    ring

theorem reuleauxCycle_mem_iff (D : ℝ) (z : ℂ) :
    reuleauxCycle D z∈reuleauxBody D ↔ z∈reuleauxBody D := by
  obtain ⟨h0,h1,h2⟩ := reuleauxCycle_generators D
  have Hz (w : ℂ) : reuleauxCycle D z∈closedBall (reuleauxCycle D w) D ↔ z∈closedBall w D := by
    simp only [mem_closedBall,reuleauxCycle_dist]
  have ha := Hz 0
  have hb := Hz (D:ℂ)
  have hc := Hz (reuleauxTop D)
  rw [h0] at ha
  rw [h1] at hb
  rw [h2] at hc
  simp only [reuleauxBody,mem_inter_iff,hc,ha,hb]
  tauto

theorem reuleauxCycle_image (D : ℝ) :
    reuleauxCycle D '' reuleauxBody D = reuleauxBody D := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (reuleauxCycle_mem_iff D w).mpr hw
  · intro hz
    obtain ⟨w,rfl⟩ := reuleauxCycle_surjective D z
    exact ⟨w,(reuleauxCycle_mem_iff D w).mp hz,rfl⟩

theorem planarProjection_turn (θ α : ℝ) (z : ℂ) :
    planarProjection θ (planeDirection α*z)=planarProjection (θ-α) z := by
  simp only [planarProjection_apply,Complex.mul_re,Complex.mul_im,planeDirection,
    Real.cos_sub,Real.sin_sub]
  ring

theorem reuleaux_width_turn_period (D : ℝ) (hD : 0<D) :
    Function.Periodic (planarWidth (reuleauxBody D)) (2*Real.pi/3) := by
  intro θ
  let K := reuleauxBody D
  let α := 2*Real.pi/3
  let c := planarProjection (θ+α) (D:ℂ)
  have hK : IsCompact K := ((isCompact_closedBall 0 D).inter_right isClosed_closedBall).inter_right isClosed_closedBall
  have hN : K.Nonempty := ⟨0,(reuleaux_generators D hD).1⟩
  have he : planarProjection (θ+α) '' K = (fun x:ℝ=>c+x) '' (planarProjection θ '' K) := by
    calc
      _ = planarProjection (θ+α) '' (reuleauxCycle D '' K) := by rw [reuleauxCycle_image]
      _ = _ := by
        rw [image_image,image_image]
        congr 1
        funext z
        simp only [Function.comp_apply,reuleauxCycle,map_add,thirdTurn,← show α=2*Real.pi/3 from rfl,
          planarProjection_turn,add_sub_cancel_right]
        rfl
  have hS := hK.image (planarProjection θ).continuous
  have hSN := hN.image (planarProjection θ)
  have hM : Monotone (fun x:ℝ=>c+x) := fun _ _ h=>add_le_add_left h _
  have hu := hM.map_csSup_of_continuousAt (continuous_const.add continuous_id).continuousAt hSN hS.bddAbove
  have hl := hM.map_csInf_of_continuousAt (continuous_const.add continuous_id).continuousAt hSN hS.bddBelow
  simp only [id_eq] at hu hl
  unfold planarWidth
  change sSup (planarProjection (θ+α) '' K)-sInf (planarProjection (θ+α) '' K) = _
  rw [he,← hu,← hl]
  ring

theorem reuleaux_body_has_exact_constant_width (D : ℝ) (hD : 0<D) (θ : ℝ) :
    planarWidth (reuleauxBody D) θ=D := by
  have hK : IsCompact (reuleauxBody D) := ((isCompact_closedBall 0 D).inter_right isClosed_closedBall).inter_right isClosed_closedBall
  have hN : (reuleauxBody D).Nonempty := ⟨0,(reuleaux_generators D hD).1⟩
  have hπ := planarWidth_periodic _ hK hN
  have hturn := reuleaux_width_turn_period D hD
  have hα : Function.Periodic (planarWidth (reuleauxBody D)) (Real.pi/3) := by
    convert hπ.sub_period hturn using 1 <;> ring
  obtain ⟨a,ha,he⟩ := hα.exists_mem_Ico₀ (by positivity) θ
  exact he.trans (reuleaux_width_on_first_cone D a hD ⟨ha.1,ha.2.le⟩)

theorem reuleaux_body_diameter (D : ℝ) (hD : 0<D) :
    Metric.diam (reuleauxBody D)=D := by
  let K := reuleauxBody D
  have hK : IsCompact K := ((isCompact_closedBall 0 D).inter_right isClosed_closedBall).inter_right isClosed_closedBall
  obtain ⟨h0,h1,_⟩ := reuleaux_generators D hD
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le hD.le
    intro z hz w hw
    let θ := (z-w).arg
    let f := planarProjection θ
    have hF := hK.image f.continuous
    have hs := le_csSup hF.bddAbove (mem_image_of_mem f hz)
    have hi := csInf_le hF.bddBelow (mem_image_of_mem f hw)
    have hW : sSup (f '' K)-sInf (f '' K)=D := reuleaux_body_has_exact_constant_width D hD θ
    have he : dist z w=f z-f w := by
      rw [← map_sub,dist_eq_norm]
      change ‖z-w‖=planarProjection θ (z-w)
      rw [planarProjection_cos_arg,show θ=(z-w).arg from rfl,sub_self,Real.cos_zero,mul_one]
    linarith only [hs,hi,hW,he]
  · exact (by simpa [dist_eq_norm,abs_of_pos hD] using (dist_le_diam_of_mem hK.isBounded h0 h1))

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem reuleaux_body_compact_convex_interior (D : ℝ) (hD : 0<D) :
    IsCompact (reuleauxBody D) ∧ Convex ℝ (reuleauxBody D) ∧ (interior (reuleauxBody D)).Nonempty := by
  let K := reuleauxBody D
  have hK : IsCompact K := ((isCompact_closedBall 0 D).inter_right isClosed_closedBall).inter_right isClosed_closedBall
  have hC : Convex ℝ K := ((convex_closedBall (0:ℂ) D).inter (convex_closedBall (D:ℂ) D)).inter
    (convex_closedBall (reuleauxTop D) D)
  let U := ball (0:ℂ) D ∩ ball (D:ℂ) D ∩ ball (reuleauxTop D) D
  have hU : IsOpen U := (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have hUK : U⊆K := fun z hz=>⟨⟨ball_subset_closedBall hz.1.1,ball_subset_closedBall hz.1.2⟩,
    ball_subset_closedBall hz.2⟩
  let m : ℂ := ((D/2:ℝ):ℂ)
  have hR : ‖m-reuleauxTop D‖<D := by
    apply (sq_lt_sq₀ (norm_nonneg _) hD.le).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [reuleauxTop,planeDirection,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Real.cos_pi_div_three,m,Complex.ofReal_re,Complex.ofReal_im]
    have hh := congrArg (fun u=>D^2*u) Real.sq_sin_pi_div_three
    nlinarith only [hh,sq_pos_of_pos hD]
  have hm : m∈U := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [mem_ball,dist_zero_right]
      change ‖((D/2:ℝ):ℂ)‖<D
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      linarith only [hD]
    · rw [mem_ball,dist_eq_norm]
      change ‖((D/2:ℝ):ℂ)-(D:ℂ)‖<D
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonpos (by linarith only [hD])]
      linarith only [hD]
    · simpa [mem_ball,dist_eq_norm] using hR
  exact ⟨hK,hC,⟨m,interior_maximal hUK hU hm⟩⟩

def reuleauxVertices (D : ℝ) (i : Fin 3) : ℂ := if i=0 then 0 else if i=1 then (D:ℂ) else reuleauxTop D

theorem reuleauxVertices_side (D : ℝ) (hD : 0<D) :
    (∀ i,reuleauxVertices D i∈reuleauxBody D) ∧ simplexSide (reuleauxVertices D) D := by
  obtain ⟨h0,h1,h2,h12,hN⟩ := reuleaux_generators D hD
  constructor
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | change ‖(0:ℂ)-(D:ℂ)‖=D; simp [abs_of_pos hD]
      | change ‖(D:ℂ)-(0:ℂ)‖=D; simp [abs_of_pos hD]
      | change ‖(0:ℂ)-reuleauxTop D‖=D; simpa using hN
      | change ‖reuleauxTop D-(0:ℂ)‖=D; simpa using hN
      | exact h12
      | exact (norm_sub_rev _ _).trans h12

theorem open_reuleaux_attains_sharp_planar_diameter (D : ℝ) (hD : 0<D) :
    let Ω := interior (reuleauxBody D)
    IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    Metric.diam Ω=D ∧ (∀ θ,planarWidth (closure Ω) θ=D) ∧
    sSup (admissibleLargestHessianParameters Ω)=diameterOptimalEigenvalue 2 D := by
  let K := reuleauxBody D
  let Ω := interior K
  obtain ⟨hK,hC,hN⟩ := reuleaux_body_compact_convex_interior D hD
  have hCl : closure Ω=K := (hC.closure_interior_eq_closure_of_nonempty_interior hN).trans hK.isClosed.closure_eq
  have hO : IsOpen Ω := isOpen_interior
  have hΩ : Convex ℝ Ω := hC.interior
  have hB := hK.isBounded.subset (interior_subset : Ω⊆K)
  have hDΩ : Metric.diam Ω=D := by rw [← Metric.diam_closure,hCl]; exact reuleaux_body_diameter D hD
  refine ⟨hO,hΩ,hB,hN,hDΩ,fun θ=>by rw [hCl]; exact reuleaux_body_has_exact_constant_width D hD θ,?_⟩
  have hJ := largest_hessian_diameter_lower_and_simplex_iff Ω hO hΩ hB hN (hDΩ.symm ▸ hD)
  dsimp only at hJ
  simp only [Complex.finrank_real_complex,hDΩ] at hJ
  let e : Fin (Module.finrank ℝ ℂ+1) ≃ Fin 3 := finCongr (by rw [Complex.finrank_real_complex])
  exact hJ.2.mpr ⟨reuleauxVertices D ∘ e,fun i=>by rw [hCl]; exact (reuleauxVertices_side D hD).1 (e i),
    fun i j hij=>(reuleauxVertices_side D hD).2 _ _ (fun he=>hij (e.injective he))⟩

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def planeReflect (flip : Bool) (z : ℂ) : ℂ := if flip then star z else z

def planeRigidMap (a q : ℂ) (flip : Bool) (z : ℂ) : ℂ := a+q*planeReflect flip z

theorem planeReflect_apply_twice (flip : Bool) (z : ℂ) :
    planeReflect flip (planeReflect flip z)=z := by cases flip <;> simp [planeReflect]

theorem planeRigidMap_isometry (a q : ℂ) (flip : Bool) (hq : ‖q‖=1) :
    Isometry (planeRigidMap a q flip) := by
  apply Isometry.of_dist_eq
  intro z w
  simp only [dist_eq_norm,planeRigidMap,add_sub_add_left_eq_sub,← mul_sub,norm_mul,hq,one_mul]
  cases flip
  · simp [planeReflect]
  · simp only [planeReflect,if_true,Complex.star_def]
    rw [← map_sub]
    exact Complex.norm_conj _

theorem planeRigidMap_surjective (a q : ℂ) (flip : Bool) (hq : ‖q‖=1) :
    Function.Surjective (planeRigidMap a q flip) := by
  intro z
  have hq0 : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  refine ⟨planeReflect flip ((z-a)/q),?_⟩
  rw [planeRigidMap,planeReflect_apply_twice]
  field_simp [hq0] <;> ring

theorem planeRigidMap_equilateral_witness (D : ℝ) (hD : 0<D) (a b c : ℂ)
    (hab : ‖b-a‖=D) (hac : ‖c-a‖=D) (hbc : ‖c-b‖=D) :
    ∃ (q : ℂ) (flip : Bool), ‖q‖=1 ∧
      planeRigidMap a q flip 0=a ∧ planeRigidMap a q flip (D:ℂ)=b ∧
      planeRigidMap a q flip (reuleauxTop D)=c := by
  let q := (b-a)/(D:ℂ)
  have hDn : (D:ℂ)≠0 := by exact_mod_cast (ne_of_gt hD)
  have hq : ‖q‖=1 := by
    rw [show q=(b-a)/(D:ℂ) from rfl,norm_div,hab,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD]
    exact div_self (ne_of_gt hD)
  have hq0 : q≠0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
  let u := (c-a)/q
  have hu : q*u=c-a := by unfold u; field_simp [hq0] <;> ring
  have huD : q*(D:ℂ)=b-a := by unfold q; field_simp [hDn]
  have hu1 : ‖u‖=D := by rw [show u=(c-a)/q from rfl,norm_div,hac,hq,div_one]
  have hu2 : ‖u-(D:ℂ)‖=D := by
    calc
      _ = ‖q*(u-(D:ℂ))‖ := by rw [norm_mul,hq,one_mul]
      _ = D := by rw [mul_sub,hu,huD,sub_sub_sub_cancel_right,hbc]
  have he1 : u.re^2+u.im^2=D^2 := by
    have h : ‖u‖^2=D^2 := congrArg (fun r:ℝ=>r^2) hu1
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    nlinarith only [h]
  have he2 : (u.re-D)^2+u.im^2=D^2 := by
    have h : ‖u-(D:ℂ)‖^2=D^2 := congrArg (fun r:ℝ=>r^2) hu2
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at h
    nlinarith only [h]
  have hRe : u.re=D/2 := by
    have h : D*(2*u.re-D)=0 := by nlinarith only [he1,he2]
    have hh := (mul_eq_zero.mp h).resolve_left (ne_of_gt hD)
    linarith only [hh]
  have hTopRe : (reuleauxTop D).re=D/2 := by
    simp only [reuleauxTop,planeDirection,Complex.smul_re,smul_eq_mul,Real.cos_pi_div_three]
    ring
  have hTopIm : (reuleauxTop D).im=D*Real.sqrt 3/2 := by
    simp only [reuleauxTop,planeDirection,Complex.smul_im,smul_eq_mul,Real.sin_pi_div_three]
    ring
  have hAbs : |u.im|=D*Real.sqrt 3/2 := by
    apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have H := congrArg (fun t=>D^2*t) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
    rw [hRe] at he1
    nlinarith only [he1,H]
  have H : ∃ flip, planeReflect flip (reuleauxTop D)=u := by
    rcases le_or_gt 0 u.im with h|h
    · refine ⟨false,?_⟩
      rw [show planeReflect false (reuleauxTop D)=reuleauxTop D from rfl]
      apply Complex.ext
      · rw [hTopRe,hRe]
      · rw [hTopIm,← hAbs,abs_of_nonneg h]
    · refine ⟨true,?_⟩
      change star (reuleauxTop D)=u
      apply Complex.ext
      · change (reuleauxTop D).re=u.re
        rw [hTopRe,hRe]
      · change -(reuleauxTop D).im=u.im
        rw [hTopIm,← hAbs,abs_of_neg h,neg_neg]
  obtain ⟨flip,hflip⟩ := H
  refine ⟨q,flip,hq,?_,?_,?_⟩
  · cases flip <;> simp [planeRigidMap,planeReflect]
  · have H' : planeReflect flip (D:ℂ)=(D:ℂ) := by cases flip <;> simp [planeReflect]
    rw [planeRigidMap,H',huD,add_sub_cancel]
  · rw [planeRigidMap,hflip,hu,add_sub_cancel]

theorem planeRigidMap_width (K : Set ℂ) (hK : IsCompact K) (hN : K.Nonempty)
    (a q : ℂ) (flip : Bool) (hq : ‖q‖=1) (θ : ℝ) :
    planarWidth (planeRigidMap a q flip '' K) θ =
      planarWidth K (if flip then -(θ-q.arg) else θ-q.arg) := by
  let c := planarProjection θ a
  let t := if flip then -(θ-q.arg) else θ-q.arg
  have hqDir : q=planeDirection q.arg := by
    apply Complex.ext
    · simpa [hq,planeDirection] using (Complex.norm_mul_cos_arg q).symm
    · simpa [hq,planeDirection] using (Complex.norm_mul_sin_arg q).symm
  have hArg (z : ℂ) : planarProjection θ (planeRigidMap a q flip z)= c+planarProjection t z := by
    simp only [planeRigidMap,map_add]
    change c+planarProjection θ (q*planeReflect flip z)= c+planarProjection t z
    congr 1
    conv_lhs => rw [hqDir,planarProjection_turn]
    cases flip
    · rfl
    · change planarProjection (θ-q.arg) (star z)=planarProjection (-(θ-q.arg)) z
      simp only [planarProjection_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,Real.cos_neg,Real.sin_neg]
      ring
  have he : planarProjection θ '' (planeRigidMap a q flip '' K)=
      (fun x:ℝ=>c+x) '' (planarProjection t '' K) := by
    rw [image_image,image_image]
    exact congrArg (fun f:ℂ→ℝ=>f '' K) (funext hArg)
  let S := planarProjection t '' K
  have hS := hK.image (planarProjection t).continuous
  have hNN := hN.image (planarProjection t)
  have hM : Monotone (fun x:ℝ=>c+x) := fun _ _ h=>add_le_add_left h _
  have hSup := hM.map_csSup_of_continuousAt (continuous_const.add continuous_id).continuousAt hNN hS.bddAbove
  have hInf := hM.map_csInf_of_continuousAt (continuous_const.add continuous_id).continuousAt hNN hS.bddBelow
  simp only [id_eq] at hSup hInf
  unfold planarWidth
  rw [he,← hSup,← hInf]
  ring

end
end Circumradius

namespace Circumradius
open Set Filter Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology
noncomputable section

theorem planar_projection_determines_convex_body_by_width_of_subset
    (K L : Set ℂ) (hK : IsCompact K) (hL : IsCompact L)
    (hN : K.Nonempty) (hC : Convex ℝ K) (hSub : K⊆L)
    (hW : ∀ θ,planarWidth K θ=planarWidth L θ) : K=L := by
  classical
  apply subset_antisymm hSub
  intro z hzL
  by_contra hzK
  obtain ⟨f,r,hfr,hrz⟩ := geometric_hahn_banach_closed_point hC hK.isClosed hzK
  let p : ℂ := ⟨f 1,f Complex.I⟩
  let θ := p.arg
  have hf (w : ℂ) : f w=‖p‖*planarProjection θ w := by
    have hdecomp : w=w.re • (1:ℂ)+w.im • Complex.I := by
      apply Complex.ext <;> simp [smul_eq_mul]
    conv_lhs => rw [hdecomp,map_add,map_smul,map_smul]
    rw [planarProjection_apply,show θ=p.arg from rfl]
    simp only [smul_eq_mul]
    calc
      _ = (‖p‖*Real.cos p.arg)*w.re+(‖p‖*Real.sin p.arg)*w.im := by
        rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
        change w.re*f 1+w.im*f Complex.I=f 1*w.re+f Complex.I*w.im
        ring
      _ = _ := by ring
  let P := planarProjection θ
  have hSK := hK.image P.continuous
  have hSL := hL.image P.continuous
  have hSubP := image_mono (f:=P) hSub
  have hNP := hN.image P
  have hu : sSup (P '' K)≤sSup (P '' L) := csSup_le_csSup hSL.bddAbove hNP hSubP
  have hl : sInf (P '' L)≤sInf (P '' K) := csInf_le_csInf hSL.bddBelow hNP hSubP
  have hEq : sSup (P '' K)-sInf (P '' K)=sSup (P '' L)-sInf (P '' L) := hW θ
  have hSupports : sSup (P '' K)=sSup (P '' L) := by linarith only [hEq,hu,hl]
  obtain ⟨w,hw,hSupport⟩ := hK.exists_sSup_image_eq hN P.continuous.continuousOn
  have hProj : P z≤P w := (le_csSup hSL.bddAbove (mem_image_of_mem P hzL)).trans_eq
    (hSupports.symm.trans hSupport)
  have hLe : f z≤f w := by
    rw [hf z,hf w]
    exact mul_le_mul_of_nonneg_left hProj (norm_nonneg _)
  exact (hfr w hw).not_ge (hrz.le.trans hLe)

theorem constant_width_diameter_minimizer_is_congruent_to_reuleaux
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω) (hB : Bornology.IsBounded Ω) (hN : Ω.Nonempty)
    (D : ℝ) (hD : 0<D) (hDΩ : Metric.diam Ω=D)
    (hW : ∀ θ,planarWidth (closure Ω) θ=D)
    (hOpt : sSup (admissibleLargestHessianParameters Ω)=diameterOptimalEigenvalue 2 D) :
    ∃ (f : ℂ→ℂ), Isometry f ∧ Function.Surjective f ∧
      closure Ω=f '' reuleauxBody D ∧ Ω=interior (f '' reuleauxBody D) := by
  classical
  let K := closure Ω
  have hK : IsCompact K := hB.isCompact_closure
  have hD0 : 0<Metric.diam Ω := hDΩ.symm ▸ hD
  have H := largest_hessian_diameter_lower_and_simplex_iff Ω hΩ hC hB hN hD0
  dsimp only at H
  simp only [Complex.finrank_real_complex,hDΩ] at H
  obtain ⟨w,hw,hS⟩ := H.2.mp hOpt
  let e : Fin 3 ≃ Fin (Module.finrank ℝ ℂ+1) := finCongr (by rw [Complex.finrank_real_complex])
  let v := w ∘ e
  have hv (i : Fin 3) : v i∈K := hw (e i)
  have hside : simplexSide v D := fun i j hij=>hS _ _ (fun h=>hij (e.injective h))
  let a := v 0
  let b := v 1
  let c := v 2
  obtain ⟨q,flip,hq,ha,hb,hc⟩ := planeRigidMap_equilateral_witness D hD a b c
    (hside 1 0 (by decide)) (hside 2 0 (by decide)) (hside 2 1 (by decide))
  let f := planeRigidMap a q flip
  have hf := planeRigidMap_isometry a q flip hq
  have hfs := planeRigidMap_surjective a q flip hq
  let J := reuleauxBody D
  let L := f '' J
  have hJ := (reuleaux_body_compact_convex_interior D hD).1
  have hL : IsCompact L := hJ.image hf.continuous
  have hDK : Metric.diam K=D := (Metric.diam_closure Ω).trans hDΩ
  have hSub : K⊆L := by
    intro z hz
    obtain ⟨w,rfl⟩ := hfs z
    have hA : dist w 0≤D := by
      rw [← hf.dist_eq,ha,← hDK]
      exact dist_le_diam_of_mem hK.isBounded hz (hv 0)
    have hB' : dist w (D:ℂ)≤D := by
      rw [← hf.dist_eq,hb,← hDK]
      exact dist_le_diam_of_mem hK.isBounded hz (hv 1)
    have hC' : dist w (reuleauxTop D)≤D := by
      rw [← hf.dist_eq,hc,← hDK]
      exact dist_le_diam_of_mem hK.isBounded hz (hv 2)
    exact ⟨w,⟨⟨hA,hB'⟩,hC'⟩,rfl⟩
  have hWL (θ : ℝ) : planarWidth L θ=D := by
    rw [show L=planeRigidMap a q flip '' J from rfl,
      planeRigidMap_width J hJ ⟨0,(reuleaux_generators D hD).1⟩ a q flip hq θ]
    exact reuleaux_body_has_exact_constant_width D hD _
  have hEq : K=L := planar_projection_determines_convex_body_by_width_of_subset K L hK hL
    (hN.mono subset_closure) hC.closure hSub (fun θ=>(hW θ).trans (hWL θ).symm)
  refine ⟨f,hf,hfs,hEq,?_⟩
  change Ω=interior L
  rw [← hEq,show K=closure Ω from rfl,
    hC.interior_closure_eq_interior_of_nonempty_interior (by rwa [hΩ.interior_eq]),hΩ.interior_eq]

end
end Circumradius

#print axioms Circumradius.reuleaux_body_has_exact_constant_width
#print axioms Circumradius.open_reuleaux_attains_sharp_planar_diameter
#print axioms Circumradius.constant_width_diameter_minimizer_is_congruent_to_reuleaux
