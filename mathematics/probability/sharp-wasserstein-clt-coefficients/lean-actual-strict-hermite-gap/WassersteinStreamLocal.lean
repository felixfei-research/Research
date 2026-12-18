import WassersteinStreamIBP

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

def crossX (p u v : ℝ) :=
  gaussInverse u * crossFactor p (gaussInverse u) (gaussInverse v) /
    (gaussianPDFReal 0 1 (gaussInverse u) * gaussianPDFReal 0 1 (gaussInverse v))
def crossY (p u v : ℝ) :=
  gaussInverse v * crossFactor p (gaussInverse u) (gaussInverse v) /
    (gaussianPDFReal 0 1 (gaussInverse u) * gaussianPDFReal 0 1 (gaussInverse v))

theorem pulled_fields_continuousAt (p u v : ℝ) (hu : u∈Ioo 0 1) (hv : v∈Ioo 0 1)
    (hn : 0<normQ (gaussInverse u) (gaussInverse v)) :
    ContinuousAt (fun z : ℝ×ℝ => pulledCovectorX p z.1 z.2) (u,v) ∧
    ContinuousAt (fun z : ℝ×ℝ => pulledCovectorY p z.1 z.2) (u,v) ∧
    ContinuousAt (fun z : ℝ×ℝ => crossX p z.1 z.2) (u,v) ∧
    ContinuousAt (fun z : ℝ×ℝ => crossY p z.1 z.2) (u,v) := by
  have hx : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.1) (u,v) :=
    (gaussInverse_continuousAt hu).comp continuous_fst.continuousAt
  have hy : ContinuousAt (fun z : ℝ×ℝ => gaussInverse z.2) (u,v) :=
    (gaussInverse_continuousAt hv).comp continuous_snd.continuousAt
  have Hx : ContinuousAt (fun z : ℝ×ℝ => hermiteScalar (gaussInverse z.1)) (u,v) :=
    (hx.pow 2).sub continuousAt_const
  have Hy : ContinuousAt (fun z : ℝ×ℝ => hermiteScalar (gaussInverse z.2)) (u,v) :=
    (hy.pow 2).sub continuousAt_const
  have HQ : ContinuousAt (fun z : ℝ×ℝ => normQ (gaussInverse z.1) (gaussInverse z.2)) (u,v) :=
    (Hx.pow 2).add (Hy.pow 2)
  have hpx := (gauss_pdf_cont 1).continuousAt.comp hx
  have hpy := (gauss_pdf_cont 1).continuousAt.comp hy
  have nx := (gaussianPDFReal_pos 0 1 (gaussInverse u) (by norm_num)).ne'
  have ny := (gaussianPDFReal_pos 0 1 (gaussInverse v) (by norm_num)).ne'
  have J := HQ.rpow_const (p:=(p-2)/2) (Or.inl hn.ne')
  have C : ContinuousAt (fun z : ℝ×ℝ => crossFactor p (gaussInverse z.1) (gaussInverse z.2)) (u,v) :=
    ((continuousAt_const.mul (HQ.rpow_const (Or.inl hn.ne'))).mul Hx).mul Hy
  exact ⟨(J.mul Hx).div hpx nx,(J.mul Hy).div hpy ny,(hx.mul C).div (hpx.mul hpy) (mul_ne_zero nx ny),
    (hy.mul C).div (hpx.mul hpy) (mul_ne_zero nx ny)⟩

theorem curl_eq_cross_sub (p u v : ℝ) :
    pulledCurl p u v = crossX p u v - crossY p u v := by
  unfold pulledCurl crossX crossY
  rw [← sub_div,sub_mul]

end HermiteGap
