import LondonActualSpinCompletedWeakDerivative
import LondonActualSpinL2Constraints
import LondonActualSpinL2SmoothDensity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable {μ:Measure LondonSpace}[IsAddHaarMeasure μ]
variable {hDim:finrank ℝ LondonSpace=3}{b:OrthonormalBasis (Fin 3) ℝ LondonSpace}{y:S→LondonSpace}

def londonSpinWaveLinear:LondonSpinEnergyHilbert μ hDim b y A c→ₗ[ℂ] LondonSpinL2 μ S where
  toFun u:=WithLp.toLp 2 (fun σ=>londonSpinEnergyMass σ u)
  map_add' u v:=by
    apply PiLp.ext;intro σ
    change londonSpinEnergyMass σ (u+v)=londonSpinEnergyMass σ u+londonSpinEnergyMass σ v
    exact map_add _ _ _
  map_smul' a u:=by
    apply PiLp.ext;intro σ
    change londonSpinEnergyMass σ (a•u)=a•londonSpinEnergyMass σ u
    exact map_smul _ _ _

lemma londonSpinWaveLinear_read (u:LondonSpinEnergyHilbert μ hDim b y A c)(σ:S→Fin 2):
    londonSpinWaveLinear u σ=londonSpinEnergyMass σ u:=rfl

lemma londonSpinWaveLinear_bound (u:LondonSpinEnergyHilbert μ hDim b y A c):
    ‖londonSpinWaveLinear u‖≤‖u‖:=by
  have H:‖londonSpinWaveLinear u‖^2≤‖u‖^2:=by
    rw [londonSpinL2_norm_sq]
    simp_rw [londonSpinWaveLinear_read]
    have H:=(actual_london_completed_spin_energy_bounds u).1
    have hK:0≤∑σ:S→Fin 2,∑i:S,∑j:Fin 3,‖londonSpinEnergyGrad σ i j u‖^2:=
      Finset.sum_nonneg (fun σ _=>Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _)))
    linarith only [H,hK]
  nlinarith only [H,norm_nonneg (londonSpinWaveLinear u),norm_nonneg u]

def londonSpinWaveCLM:LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] LondonSpinL2 μ S:=
  londonSpinWaveLinear.mkContinuous 1 (fun u=>by simpa only [one_mul] using londonSpinWaveLinear_bound u)

lemma londonSpinWaveCLM_read (u:LondonSpinEnergyHilbert μ hDim b y A c)(σ:S→Fin 2):
    londonSpinWaveCLM u σ=londonSpinEnergyMass σ u:=rfl

lemma londonSpinWaveCLM_core_sector (f:LondonSpinEnergyCarrier μ hDim b y A c):
    londonSpinWaveCLM (londonSpinCompletionEmbed f)∈londonSpinL2Sector μ A c:=by
  let F:=londonSpinWaveCLM (londonSpinCompletionEmbed f)
  have hF(σ:S→Fin 2):∀ᵐq∂londonManyMeasure μ S,F σ q=f.core.val q σ:=by
    unfold F
    rw [londonSpinWaveCLM_read,londonSpinEnergyMass_core]
    exact londonSpinCoreMass_ae f.core σ
  apply (londonSpinL2Sector_ae_iff μ A c F f.core.val hF).2
  refine ⟨?_,?_⟩
  · intro i j hij σ
    exact Eventually.of_forall (fun q=>f.core.property.2.1 i j hij q σ)
  · intro σ
    exact Eventually.of_forall (fun q=>f.core.property.2.2 q σ)

lemma londonSpinWaveCLM_sector (u:LondonSpinEnergyHilbert μ hDim b y A c):
    londonSpinWaveCLM u∈londonSpinL2Sector μ A c:=by
  let e:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=londonSpinCompletionEmbed
  have hD:DenseRange e:=Completion.denseRange_coe
  have hC:IsClosed {v:LondonSpinEnergyHilbert μ hDim b y A c|londonSpinWaveCLM v∈londonSpinL2Sector μ A c}:=
    (londonSpinL2Sector_closed μ A c).preimage londonSpinWaveCLM.continuous
  exact hD.induction_on u hC londonSpinWaveCLM_core_sector

/-- Canonical complete Coulomb energy space continuously embedded into
the exact closed ordinary physical spin L² sector. -/
def londonSpinPhysicalEmbedding:
    LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] londonSpinL2Sector μ A c:=
  londonSpinWaveCLM.codRestrict _ londonSpinWaveCLM_sector

theorem londonSpinPhysicalEmbedding_injective:
    Function.Injective (londonSpinPhysicalEmbedding (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)):=by
  intro u v h
  let z:=u-v
  have hz:londonSpinWaveCLM z=0:=by
    unfold z
    rw [map_sub,show londonSpinWaveCLM u=londonSpinWaveCLM v from congrArg Subtype.val h,_root_.sub_self]
  have hM(σ:S→Fin 2):londonSpinEnergyMass σ z=0:=by
    rw [←londonSpinWaveCLM_read,hz]
    rfl
  exact sub_eq_zero.mp (actual_london_spin_energy_mass_injective z hM)

theorem londonSpinPhysicalEmbedding_dense:
    DenseRange (londonSpinPhysicalEmbedding (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)):=by
  rw [Metric.denseRange_iff]
  intro F ε he
  let G:LondonSpinL2 μ S:=F.val
  let g:LondonRawSpinWave (S:=S):=fun q σ=>G σ q
  have hF:londonWeakFermionic μ g∧londonWeakSpinEigen μ A c g:=
    (londonSpinL2Sector_ae_iff μ A c G g (fun σ=>Eventually.of_forall (fun q=>rfl))).1 F.property
  let δ:ℝ:=ε^2/((Fintype.card (S→Fin 2):ℝ)+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨f,hNear⟩:=actual_london_spin_sector_L2_dense μ g (fun σ=>(Lp.stronglyMeasurable (G σ)).measurable)
    (fun σ=>Lp.memLp (G σ)) A c hF.1 hF.2 hδ
  let core:LondonSpinEnergyCarrier μ hDim b y A c:=⟨f⟩
  let u:=londonSpinCompletionEmbed core
  refine ⟨u,?_⟩
  have Hσ(σ:S→Fin 2):‖londonCompactSpinMassLinear μ σ f-G σ‖^2<δ:=by
    rw [LondonOperator.lpL2_complex_norm_sq]
    have H:(∫q,‖(londonCompactSpinMassLinear μ σ f-G σ) q‖^2∂londonManyMeasure μ S)=
        ∫q,‖f.val q σ-g q σ‖^2∂londonManyMeasure μ S:=by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (londonCompactSpinMassLinear μ σ f) (G σ),londonSpinCoreMass_ae (μ:=μ) f σ] with q h1 h2
      change ‖(londonCompactSpinMassLinear μ σ f-G σ) q‖^2=‖f.val q σ-G σ q‖^2
      rw [show (londonCompactSpinMassLinear μ σ f-G σ) q=londonCompactSpinMassLinear μ σ f q-G σ q from h1,h2]
    rw [H];exact hNear σ
  have hNorm:‖(londonSpinPhysicalEmbedding u:londonSpinL2Sector μ A c)-F‖^2<ε^2:=by
    change ‖londonSpinWaveCLM u-G‖^2<ε^2
    rw [londonSpinL2_norm_sq]
    change (∑σ:S→Fin 2,‖londonSpinWaveCLM u σ-G σ‖^2)<ε^2
    unfold u core
    simp_rw [londonSpinWaveCLM_read,londonSpinEnergyMass_core]
    have H: (∑σ:S→Fin 2,‖londonCompactSpinMassLinear μ σ f-G σ‖^2)≤∑σ:S→Fin 2,δ:=
      Finset.sum_le_sum (fun σ _=>(Hσ σ).le)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
    have hδ':(Fintype.card (S→Fin 2):ℝ)*δ<ε^2:=by
      unfold δ
      have hPos:0<(Fintype.card (S→Fin 2):ℝ)+1:=by positivity
      rw [←mul_div_assoc,div_lt_iff₀ hPos]
      nlinarith only [sq_pos_of_pos he]
    exact H.trans_lt hδ'
  rw [dist_comm,dist_eq_norm]
  nlinarith only [hNorm,norm_nonneg (londonSpinPhysicalEmbedding u-F),he]

#print axioms londonSpinPhysicalEmbedding_injective
#print axioms londonSpinPhysicalEmbedding_dense
end
end LondonLower
