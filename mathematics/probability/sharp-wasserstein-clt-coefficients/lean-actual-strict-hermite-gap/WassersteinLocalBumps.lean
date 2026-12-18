import WassersteinCurl
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

abbrev localX : ℝ := gaussianCDF 0
abbrev localY : ℝ := gaussianCDF 2

theorem continuousAt_pulledCurl (p u v : ℝ) (hu : u∈Ioo 0 1) (hv : v∈Ioo 0 1)
    (hn : 0<normQ (gaussInverse u) (gaussInverse v)) :
    ContinuousAt (fun z : ℝ×ℝ => pulledCurl p z.1 z.2) (u,v) := by
  have C1 : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.1) (u,v) :=
    (gaussInverse_continuousAt hu).comp continuous_fst.continuousAt
  have C2 : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.2) (u,v) :=
    (gaussInverse_continuousAt hv).comp continuous_snd.continuousAt
  have Q : ContinuousAt (fun z : ℝ×ℝ => normQ (gaussInverse z.1) (gaussInverse z.2)) (u,v) := by
    unfold normQ hermiteScalar
    exact ((C1.pow 2).sub continuousAt_const).pow 2 |>.add (((C2.pow 2).sub continuousAt_const).pow 2)
  have Hx : ContinuousAt (fun z : ℝ×ℝ => hermiteScalar (gaussInverse z.1)) (u,v) :=
    (C1.pow 2).sub continuousAt_const
  have Hy : ContinuousAt (fun z : ℝ×ℝ => hermiteScalar (gaussInverse z.2)) (u,v) :=
    (C2.pow 2).sub continuousAt_const
  unfold pulledCurl crossFactor
  apply ContinuousAt.div ?_ ?_ ?_
  · exact (C1.sub C2).mul (((continuousAt_const.mul (Q.rpow_const (Or.inl hn.ne'))).mul Hx).mul Hy)
  · exact ((gauss_pdf_cont 1).continuousAt.comp C1).mul ((gauss_pdf_cont 1).continuousAt.comp C2)
  · exact mul_ne_zero (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'
      (gaussianPDFReal_pos _ _ _ (by norm_num)).ne'

theorem positive_curl_box (p : ℝ) (hp : 2<p) :
    ∃ r>0, ∃ δ>0, δ<1/2 ∧
      (Icc (localX-r) (localX+r) ×ˢ Icc (localY-r) (localY+r)) ⊆ (Ioo δ (1-δ) ×ˢ Ioo δ (1-δ)) ∧
      ∀ z ∈ Icc (localX-r) (localX+r) ×ˢ Icc (localY-r) (localY+r),
        0<normQ (gaussInverse z.1) (gaussInverse z.2) ∧ 0<pulledCurl p z.1 z.2 := by
  have hX := realCDF_gauss_in01 0
  have hY := realCDF_gauss_in01 2
  have hN : 0<normQ (gaussInverse localX) (gaussInverse localY) := by
    simp [localX,localY,gaussInverse_left,normQ,hermiteScalar]; norm_num
  have hC := continuousAt_pulledCurl p localX localY hX hY hN
  have hCpos : ∀ᶠ z in 𝓝 (localX,localY), 0<pulledCurl p z.1 z.2 :=
    hC.tendsto.eventually (Ioi_mem_nhds (pulledCurl_positive p hp))
  have hx : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.1) (localX,localY) :=
    (gaussInverse_continuousAt hX).comp (f := Prod.fst) (show ContinuousAt Prod.fst (localX,localY) from continuous_fst.continuousAt)
  have hy : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.2) (localX,localY) :=
    (gaussInverse_continuousAt hY).comp (f := Prod.snd) (show ContinuousAt Prod.snd (localX,localY) from continuous_snd.continuousAt)
  have hNc : ContinuousAt (fun z : ℝ×ℝ => normQ (gaussInverse z.1) (gaussInverse z.2)) (localX,localY) := by
    unfold normQ hermiteScalar
    exact ((hx.pow 2).sub continuousAt_const).pow 2 |>.add (((hy.pow 2).sub continuousAt_const).pow 2)
  have hNpos := hNc.tendsto.eventually (Ioi_mem_nhds hN)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (hNpos.and hCpos)
  let δ := min (min localX (1-localX)) (min localY (1-localY)) / 4
  have hd0 : 0<δ := by
    unfold δ
    exact div_pos (lt_min (lt_min hX.1 (sub_pos.mpr hX.2)) (lt_min hY.1 (sub_pos.mpr hY.2))) (by norm_num)
  have hL : 4*δ ≤ localX ∧ 4*δ ≤ 1-localX ∧ 4*δ ≤ localY ∧ 4*δ ≤ 1-localY := by
    unfold δ
    have a := min_le_left (min localX (1-localX)) (min localY (1-localY))
    have b := min_le_right (min localX (1-localX)) (min localY (1-localY))
    exact ⟨by linarith [a.trans (min_le_left _ _)],by linarith [a.trans (min_le_right _ _)],
      by linarith [b.trans (min_le_left _ _)],by linarith [b.trans (min_le_right _ _)]⟩
  let r := min δ (e/2)
  have hr : 0<r := lt_min hd0 (by positivity)
  have hrδ : r≤δ := min_le_left _ _
  have hre : r<e := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨r,hr,δ,hd0,by linarith [hL.1,hL.2.1],?_,?_⟩
  · intro z ⟨hx',hy'⟩
    exact ⟨⟨by linarith [hx'.1,hL.1],by linarith [hx'.2,hL.2.1]⟩,
      ⟨by linarith [hy'.1,hL.2.2.1],by linarith [hy'.2,hL.2.2.2]⟩⟩
  · intro z ⟨hx',hy'⟩
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨(abs_le.mpr ⟨by linarith [hx'.1],by linarith [hx'.2]⟩).trans_lt hre,
      (abs_le.mpr ⟨by linarith [hy'.1],by linarith [hy'.2]⟩).trans_lt hre⟩

end HermiteGap
