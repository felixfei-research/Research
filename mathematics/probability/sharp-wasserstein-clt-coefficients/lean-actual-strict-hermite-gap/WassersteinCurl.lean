import WassersteinGaussianCoordinates

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

def hermiteScalar (x : ℝ) := x^2-1

def normQ (x y : ℝ) := hermiteScalar x ^ 2 + hermiteScalar y ^ 2

def costCovectorX (p x y : ℝ) := (normQ x y) ^ ((p-2)/2) * hermiteScalar x
def costCovectorY (p x y : ℝ) := (normQ x y) ^ ((p-2)/2) * hermiteScalar y

def crossFactor (p x y : ℝ) :=
  2*(p-2)*(normQ x y)^((p-4)/2)*hermiteScalar x*hermiteScalar y

theorem hermiteScalar_deriv (x : ℝ) : HasDerivAt hermiteScalar (2*x) x := by
  unfold hermiteScalar
  simpa using (hasDerivAt_pow 2 x).sub_const 1

theorem normQ_deriv_y (x y : ℝ) :
    HasDerivAt (normQ x) (4*y*hermiteScalar y) y := by
  unfold normQ
  convert ((hermiteScalar_deriv y).pow 2).const_add (hermiteScalar x ^ 2) using 1
  norm_num
  ring

theorem normQ_deriv_x (x y : ℝ) :
    HasDerivAt (fun v => normQ v y) (4*x*hermiteScalar x) x := by
  unfold normQ
  convert ((hermiteScalar_deriv x).pow 2).add_const (hermiteScalar y ^ 2) using 1
  norm_num
  ring

theorem covectorCrossY (p x y : ℝ) (h : 0<normQ x y) :
    HasDerivAt (costCovectorX p x) (y*crossFactor p x y) y := by
  unfold costCovectorX crossFactor
  have H := ((normQ_deriv_y x y).rpow_const (p:=(p-2)/2)
    (Or.inl (ne_of_gt h))).mul_const (hermiteScalar x)
  convert H using 1
  rw [show (p-2)/2-1=(p-4)/2 by ring]
  ring

theorem covectorCrossX (p x y : ℝ) (h : 0<normQ x y) :
    HasDerivAt (fun v => costCovectorY p v y) (x*crossFactor p x y) x := by
  unfold costCovectorY crossFactor
  have H := ((normQ_deriv_x x y).rpow_const (p:=(p-2)/2)
    (Or.inl (ne_of_gt h))).mul_const (hermiteScalar y)
  convert H using 1
  rw [show (p-2)/2-1=(p-4)/2 by ring]
  ring

theorem curl_positive_swap (p : ℝ) (hp : 2<p) :
    0 < ((0:ℝ)-2)*crossFactor p 0 2 := by
  unfold crossFactor normQ hermiteScalar
  norm_num
  have H := Real.rpow_pos_of_pos (show (0:ℝ)<10 by norm_num) ((p-4)/2)
  nlinarith [mul_pos (sub_pos.mpr hp) H]

def pulledCovectorX (p u v : ℝ) :=
    costCovectorX p (gaussInverse u) (gaussInverse v) / gaussianPDFReal 0 1 (gaussInverse u)

def pulledCovectorY (p u v : ℝ) :=
    costCovectorY p (gaussInverse u) (gaussInverse v) / gaussianPDFReal 0 1 (gaussInverse v)

def pulledCurl (p u v : ℝ) :=
    (gaussInverse u-gaussInverse v)*crossFactor p (gaussInverse u) (gaussInverse v) /
      (gaussianPDFReal 0 1 (gaussInverse u)*gaussianPDFReal 0 1 (gaussInverse v))

theorem pulledCrossY (p u v : ℝ) (hv : v∈Ioo 0 1)
    (hn : 0<normQ (gaussInverse u) (gaussInverse v)) :
    HasDerivAt (pulledCovectorX p u)
      (gaussInverse v*crossFactor p (gaussInverse u) (gaussInverse v)/
        (gaussianPDFReal 0 1 (gaussInverse u)*gaussianPDFReal 0 1 (gaussInverse v))) v := by
  have H := ((covectorCrossY p _ _ hn).comp v (gaussInverse_deriv hv)).div_const
    (gaussianPDFReal 0 1 (gaussInverse u))
  convert H using 1
  ring

theorem pulledCrossX (p u v : ℝ) (hu : u∈Ioo 0 1)
    (hn : 0<normQ (gaussInverse u) (gaussInverse v)) :
    HasDerivAt (fun s => pulledCovectorY p s v)
      (gaussInverse u*crossFactor p (gaussInverse u) (gaussInverse v)/
        (gaussianPDFReal 0 1 (gaussInverse u)*gaussianPDFReal 0 1 (gaussInverse v))) u := by
  have H := ((covectorCrossX p _ _ hn).comp u (gaussInverse_deriv hu)).div_const
    (gaussianPDFReal 0 1 (gaussInverse v))
  convert H using 1
  ring

theorem pulledCurl_positive (p : ℝ) (hp : 2<p) :
    0<pulledCurl p (gaussianCDF 0) (gaussianCDF 2) := by
  unfold pulledCurl
  simp only [gaussInverse_left]
  exact div_pos (curl_positive_swap p hp)
    (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (gaussianPDFReal_pos _ _ _ (by norm_num)))

end HermiteGap
