import ASEP1DLinePairEndpointGeometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineEndpoint_cylinderEstimate (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (t:NNReal):
    (lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos (lineCylinderToLp ρ hρ hρ1 F) t)^2≤
      4*(t:ℝ)*(-inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F)))+
        4*(t:ℝ)^2*‖lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F)‖^2:=by
  let f:=lineCylinderToLp ρ hρ hρ1 F
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  let g:=lineCylinderToLp ρ hρ hρ1 G
  let X:=lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos f
  let A:=-inner ℝ f g
  let C:=‖g‖
  let B:Set ℝ:=X '' Set.Iic t
  let K:=sSup B
  have hA:0≤A:=by
    have h:=lineGeneratorGraph_dissipative m S hS ρ hρ hρ1 p hp hpos L hL hZ (f,g) ⟨F,rfl⟩
    exact neg_nonneg.mpr h
  have hC:0≤C:=norm_nonneg _
  have hX(v:NNReal):0≤X v:=norm_nonneg _
  have hNE:B.Nonempty:=⟨X 0,⟨0,show (0:NNReal)∈Set.Iic t from Set.mem_Iic.mpr (zero_le _),rfl⟩⟩
  have hBB:BddAbove B:=⟨2*‖f‖,by rintro x ⟨v,hv,rfl⟩;exact lineEndpointNorm_bound m S hS ρ hρ hρ1 p hp hpos f v⟩
  have hK(v:NNReal)(hv:v≤t):X v≤K:=le_csSup hBB ⟨v,hv,rfl⟩
  have hK0:0≤K:=(hX 0).trans (hK 0 (zero_le _))
  have hT(v:NNReal)(hv:v≤t):(X v)^2≤2*(t:ℝ)*A+2*(t:ℝ)*C*K:=by
    rw [lineEndpointNorm_sq]
    have hD:=linePairOperator_Dynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ f F v
    change inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos v f)-inner ℝ f f=
      ∫s in 0..(v:ℝ),inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal g) at hD
    rw [real_inner_self_eq_norm_sq] at hD
    have hI:=linePairCylinder_time_intervalIntegrable m S hS ρ hρ hρ1 p hp hpos f G v
    have H:∫s in 0..(v:ℝ),-inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal g)≤
        ∫s in 0..(v:ℝ),A+C*K:=by
      apply intervalIntegral.integral_mono_on (by positivity) hI.neg intervalIntegrable_const
      intro s hs
      have hs0:0≤s:=hs.1
      have hsT:s.toNNReal≤t:=by exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs0];exact hs.2.trans (NNReal.coe_le_coe.mpr hv))
      have hh:=linePairEndpoint_crossBound m S hS ρ hρ hρ1 p hp hpos f g s.toNNReal
      change |inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal g)-inner ℝ f g|≤X s.toNNReal*C at hh
      have H1:-(inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal g)-inner ℝ f g)≤K*C:=(neg_le_abs _).trans (hh.trans (mul_le_mul_of_nonneg_right (hK _ hsT) hC))
      change -inner ℝ f (linePairOperator m S hS ρ hρ hρ1 p hp hpos s.toNNReal g)≤A+C*K
      unfold A
      linarith
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    have hv':(v:ℝ)≤t:=NNReal.coe_le_coe.mpr hv
    have hN:0≤A+C*K:=add_nonneg hA (mul_nonneg hC hK0)
    have HH:=mul_le_mul_of_nonneg_right hv' hN
    nlinarith only [hD,H,HH]
  let Z:=2*(t:ℝ)*A+2*(t:ℝ)*C*K
  have hZ0:0≤Z:=by unfold Z;positivity
  have hKs:K≤Real.sqrt Z:=csSup_le hNE (by
    rintro x ⟨v,hv,rfl⟩
    apply (sq_le_sq₀ (hX v) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hZ0]
    exact hT v hv)
  have hKsq:K^2≤Z:=by have h:K^2≤(Real.sqrt Z)^2:=(sq_le_sq₀ hK0 (Real.sqrt_nonneg _)).mpr hKs; rwa [Real.sq_sqrt hZ0] at h
  have hFinal:K^2≤4*(t:ℝ)*A+4*(t:ℝ)^2*C^2:=by unfold Z at hKsq;nlinarith only [hKsq,sq_nonneg (K-2*(t:ℝ)*C)]
  exact ((sq_le_sq₀ (hX t) hK0).mpr (hK t le_rfl)).trans hFinal
#print axioms lineEndpoint_cylinderEstimate
end
end ASEP1D
