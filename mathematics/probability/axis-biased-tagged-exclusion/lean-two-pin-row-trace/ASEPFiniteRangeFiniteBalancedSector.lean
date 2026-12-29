import ASEPFiniteRangeFiniteGradientSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeFiniteBalancedGradient {ι:Type*} [Fintype ι] (q:ι→ι→ℝ):
    (ι→ℝ)→ₗ[ℝ] (ι×ι→ℝ) where
  toFun f e:=Real.sqrt (q e.1 e.2)*(f e.2-f e.1)
  map_add' f g:=by funext e; simp only [Pi.add_apply];ring
  map_smul' c f:=by funext e; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def asepFiniteRangeFiniteBalancedPair {ι:Type*} [Fintype ι] (q:ι→ι→ℝ):
    (ι→ℝ)→ₗ[ℝ] (ι→ℝ)→ₗ[ℝ] ℝ:=
  LinearMap.mk₂ ℝ (fun f g=>∑i,∑j,q i j*f i*(g j-g i))
    (by intro f g h; simp only [Pi.add_apply,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring)
    (by intro c f g; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring)
    (by intro f g h; simp only [Pi.add_apply,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring)
    (by intro c f g; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring)

theorem asepFiniteRangeFiniteBalancedKernel {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j)
    (f:ι→ℝ) (h:asepFiniteRangeFiniteBalancedGradient q f=0) (i j:ι):
    q i j*(f j-f i)=0:=by
  have H:Real.sqrt (q i j)*(f j-f i)=0:=congrFun h (i,j)
  rcases mul_eq_zero.mp H with h0|h0
  · have hs:=Real.sq_sqrt (hq i j)
    rw [h0,zero_pow (by decide)] at hs
    rw [←hs,zero_mul]
  · rw [h0,mul_zero]

theorem asepFiniteRangeFiniteBalancedSector {ι:Type*} [Fintype ι]
    (q:ι→ι→ℝ) (hq:∀i j,0≤q i j) (hbalance:∀i,(∑j,q i j)=(∑j,q j i)):
    ∃C:ℝ,0≤C∧∀f g,
      |∑i,∑j,q i j*f i*(g j-g i)|≤C*‖asepFiniteRangeFiniteBalancedGradient q f‖*
        ‖asepFiniteRangeFiniteBalancedGradient q g‖:=by
  let G:=asepFiniteRangeFiniteBalancedGradient q
  let B:=asepFiniteRangeFiniteBalancedPair q
  have hr(f g:ι→ℝ)(h:G g=0):B f g=0:=by
    change (∑i,∑j,q i j*f i*(g j-g i))=0
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have H:=asepFiniteRangeFiniteBalancedKernel q hq g h i j
    calc
      _=f i*(q i j*(g j-g i)):=by ring
      _=0:=by rw [H,mul_zero]
  have hl(f g:ι→ℝ)(h:G f=0):B f g=0:=by
    change (∑i,∑j,q i j*f i*(g j-g i))=0
    have H(i j:ι):q i j*f i*(g j-g i)=q i j*(f j*g j)-q i j*(f i*g i):=by
      have H0:=asepFiniteRangeFiniteBalancedKernel q hq f h i j
      linear_combination -g j*H0
    simp_rw [H,Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,←hbalance]
  obtain ⟨C,hC,hB⟩:=asepFiniteRangeFiniteGradientSector G B hl hr
  exact ⟨C,hC,fun f g=>hB f g⟩

#print axioms asepFiniteRangeFiniteBalancedGradient
#print axioms asepFiniteRangeFiniteBalancedKernel
#print axioms asepFiniteRangeFiniteBalancedSector
end
end ASEPTwoPin
