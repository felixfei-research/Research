import ASEPFiniteRangeGeneratingSupportPhysicalJ1BL
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepLipschitzInfEnvelope {E:Type*}[PseudoMetricSpace E](f:E→ℝ)(n:ℕ)(x:E):ℝ:=sInf (Set.range fun y=>f y+(n:ℝ)*dist x y)
theorem asepLipschitzInfEnvelopeBounded {E:Type*}[PseudoMetricSpace E](f:E→ℝ)(B:ℝ)(hB:∀x,|f x|≤B)(n:ℕ)(x:E):
    -B≤asepLipschitzInfEnvelope f n x∧asepLipschitzInfEnvelope f n x≤f x:=by
  let S:=Set.range fun y=> f y+(n:ℝ)*dist x y
  have hs:S.Nonempty:=⟨_,⟨x,rfl⟩⟩
  have hb:∀z∈S,-B≤z:=by
    rintro z ⟨y,rfl⟩
    have H:= (abs_le.mp (hB y)).1
    linarith [mul_nonneg (Nat.cast_nonneg n) (dist_nonneg (x:=x) (y:=y))]
  refine ⟨le_csInf hs hb,?_⟩
  have H:sInf S≤f x+(n:ℝ)*dist x x:=csInf_le ⟨-B,hb⟩ ⟨x,rfl⟩
  simpa using H
theorem asepLipschitzInfEnvelopeLipschitz {E:Type*}[PseudoMetricSpace E](f:E→ℝ)(B:ℝ)(hB:∀x,|f x|≤B)(n:ℕ):
    LipschitzWith (n:NNReal) (asepLipschitzInfEnvelope f n):=by
  have H(x y:E):asepLipschitzInfEnvelope f n x≤asepLipschitzInfEnvelope f n y+(n:ℝ)*dist x y:=by
    let S:=Set.range fun z=>f z+(n:ℝ)*dist y z
    have hs:S.Nonempty:=⟨_,⟨y,rfl⟩⟩
    have hb:BddBelow S:=⟨-B,by rintro a ⟨z,rfl⟩;linarith [(abs_le.mp (hB z)).1,mul_nonneg (Nat.cast_nonneg n) (dist_nonneg (x:=y) (y:=z))]⟩
    change asepLipschitzInfEnvelope f n x≤sInf S+(n:ℝ)*dist x y
    apply sub_le_iff_le_add.mp
    apply le_csInf hs
    rintro q ⟨z,rfl⟩
    have hbX:BddBelow (Set.range fun z=>f z+(n:ℝ)*dist x z):=⟨-B,by rintro a ⟨z,rfl⟩;linarith [(abs_le.mp (hB z)).1,mul_nonneg (Nat.cast_nonneg n) (dist_nonneg (x:=x) (y:=z))]⟩
    have h:asepLipschitzInfEnvelope f n x≤f z+(n:ℝ)*dist x z:=csInf_le hbX ⟨z,rfl⟩
    have ht:=mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg n:0≤(n:ℝ))
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_le]
  push_cast
  constructor
  · have h:=H y x;rw [dist_comm y x] at h;linarith
  · linarith [H x y]
#print axioms asepLipschitzInfEnvelopeBounded
#print axioms asepLipschitzInfEnvelopeLipschitz
end
end ASEPTwoPin
