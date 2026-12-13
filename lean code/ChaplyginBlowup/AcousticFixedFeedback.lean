import ChaplyginBlowup.AcousticScalarResidual
import ChaplyginBlowup.AcousticMassRawLeibniz
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! The fixed part of the physical acoustic feedback is linear in the
actual logarithmic gradient of the weight. Its derivative bounds give
the fixed part of the differentiated commutator. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def staticPressureFeedbackMap : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  -((compL ℝ AcousticFibre Space AcousticFibre (energyPairMap.comp (inr ℝ ℝ Space))).comp
    (smulRightL ℝ AcousticFibre Space (WithLp.fstL 2 ℝ ℝ Space)))

def staticScalarFeedbackMap : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  -((compL ℝ AcousticFibre ℝ AcousticFibre (energyPairMap.comp (inl ℝ ℝ Space))).comp
    (((compL ℝ AcousticFibre Space ℝ).flip (WithLp.sndL 2 ℝ ℝ Space)).comp
      (innerSL ℝ (E := Space))))

theorem weightedKineticPressureFeedback_static (a R : ℝ) (z : SpaceTime) :
    weightedKineticPressureFeedback a R (fun _ => 1) (fun _ => 0) z =
      staticPressureFeedbackMap (conjugatingLogGradient a R z.2) := by
  apply ContinuousLinearMap.ext
  intro w
  let g := conjugatingLogGradient a R z.2
  have hZero : velocitySkew (fun _ : SpaceTime => (0:Space)) z = 0 := by
    simp [velocitySkew,velocityJacobian]
  change energyPairMap (0,weightedPressureOperator a R (fun _ => 1) (fun _ => 0) z (w.fst,w.snd)) =
    -energyPairMap (0,w.fst • g)
  rw [← map_neg,weightedPressureOperator_apply,hZero]
  simp [conjugatingPressureSource,g]

theorem weightedKineticScalarFeedback_static (a R : ℝ) (z : SpaceTime) :
    weightedKineticScalarFeedback a R (fun _ => 1) (fun _ => 0) (fun _ => 0) z =
      staticScalarFeedbackMap (conjugatingLogGradient a R z.2) := by
  apply ContinuousLinearMap.ext
  intro w
  let g := conjugatingLogGradient a R z.2
  change energyPairMap (weightedScalarOperator a R (fun _ => 1) (fun _ => 0) (fun _ => 0) z
    (w.fst,w.snd),0) = -energyPairMap (⟪g,w.snd⟫,0)
  rw [← map_neg,weightedScalarOperator_apply]
  simp [conjugatingScalarSource,g]

private theorem exists_fixedFeedbackDerivativeBound (a : ℝ) {R : ℝ} (hR : 0 < R)
    (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) :
    let Q₀ := M ∘ conjugatingLogGradient a R
    ContDiff ℝ ∞ Q₀ ∧ ∃ B : List Space → ℝ,
      (∀ l x, ‖orderedDerivative l Q₀ x‖ ≤ B l) ∧
      ∀ m (I : List (Fin 3)), I.length ≤ m → B (I.map axis) ≤
        ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)) := by
  intro Q₀
  have hg := conjugatingLogGradient_contDiff a hR
  obtain ⟨b,hb,hunit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  refine ⟨M.contDiff.comp hg,fun l => ‖M‖*b l,?_,?_⟩
  · intro l x
    rw [show orderedDerivative l Q₀ x = M (orderedDerivative l (conjugatingLogGradient a R) x) from
      orderedDerivative_map isOpen_univ l M hg.contDiffOn (mem_univ x)]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb l x) (norm_nonneg _))
  · intro m I hI
    have hDir : ∀ d ∈ I.map axis, ‖d‖ ≤ 1 := by
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp [axis,PiLp.norm_single]
    change ‖M‖ * b (I.map axis) ≤ _
    rw [hunit _ hDir,List.length_map]
    exact mul_le_mul_of_nonneg_left (conjugatingLogGradient_coordinate_growth_le a hR hI) (norm_nonneg M)

set_option maxHeartbeats 12000000 in
theorem exists_tame_weightedFeedbackComm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ {a R : ℝ}, 0 < R → ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      {Q : Space → AcousticFibre →L[ℝ] AcousticFibre} (hQ : ContDiff ℝ ∞ Q)
      (s : List Space → ℝ) (hs : ∀ l x, ‖orderedDerivative l Q x‖ ≤ s l)
      (U : List Space → EnergySpace),
    HasSpatialWeakDerivativesTo (m-1) U →
    let A (l : List Space) := orderedDerivative l
      (fun x => hilbertOperatorEntries B (Q x-M (conjugatingLogGradient a R x)))
    (∀ l : List Space, l.length ≤ m → MemLp (A l) 2 (volume : Measure Space)) →
    ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
    (∀ l : List (Fin 3), l.length ≤ b → lpNorm (A (l.map axis)) 2 volume ≤ A₀) →
    (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ l : List (Fin 3), l.length ≤ m → lpNorm (A (l.map axis)) 2 volume ≤ A₁) →
    (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    ‖spatialWeakCommutator (spatialOrderedMultiplier hQ s hs) U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁))+
      (2:ℝ)^m*(‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)))*U₁ := by
  obtain ⟨C,hC,hComm⟩ := exists_tame_orderedSpatialMultiplier_commutator_norm B
  refine ⟨C,hC,?_⟩
  intro I b m hb hbm a R hR M Q hQ s hs U hU A hMem A₀ U₀ A₁ U₁ hA₀ hU₀ hLow huLow hHi huHi
  obtain ⟨hQ₀,b₀,hb₀,hCount⟩ := exists_fixedFeedbackDerivativeBound a hR M
  exact hComm I b hb hbm hQ s hs (M ∘ conjugatingLogGradient a R) hQ₀ b₀ hb₀
    U hU hMem hA₀ hU₀ hLow huLow hHi huHi (by positivity) (fun J _ hJ => hCount m J hJ)

end ChaplyginBlowup.Acoustic
