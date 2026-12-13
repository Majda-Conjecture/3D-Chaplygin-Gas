import ChaplyginBlowup.AcousticPressureMultiplierContinuity
import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPhysicalFeedbackTimeL2
import ChaplyginBlowup.AcousticPressureFixedFeedbackCap

/-! Supply the multiplier data for both terms in the raw pressure source
directly from the physical Sobolev norms of the original background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_finitePressureFeedback_multiplierData_of_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
    ∀ {T a R P : ℝ} (hT : 0 ≤ T), 0 < R → 2 ≤ P → ∀ {b m : ℕ}, b ≤ m → (b < m → 0 < b) →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+3) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+3)) (fun l => G l t)) →
    (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (G [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    let M₀ := max ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    let N (j : ℕ) := (3:ℝ)^(j+1)*B j
    let D := M₀*(|a| * (max 1 (R⁻¹))^(b+1)*(2:ℝ)^((b+1)^2))+
      C₁*((max 1 (R⁻¹))^(b+3)*acousticFeedbackDerivativeFactor a P (b+2))*N (b+2)
    let L (j : ℕ) := C₀*((max 1 (R⁻¹))^(j+1)*acousticFeedbackDerivativeFactor a P j)*N j
    let bounds (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
        (F : I → Space → AcousticFibre →L[ℝ] AcousticFibre) :=
      ∀ᵐ t ∂timeMeasure T,
        let g (l : List Space) := orderedDerivative l
          (fun x => hilbertOperatorEntries A (F (projIcc 0 T hT t) x-M (conjugatingLogGradient a R x)))
        (∀ l : List Space, l.length ≤ m → MemLp (g l) 2 (volume : Measure Space)) ∧
        (∀ α : List (Fin 3), α.length ≤ b → lpNorm (g (α.map axis)) 2 volume ≤ L b) ∧
        ∀ α : List (Fin 3), α.length ≤ m → lpNorm (g (α.map axis)) 2 volume ≤ L m
    ∃ (_hK : ∀ t, ContDiff ℝ ∞ (K t)) (_hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (M N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace)),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (K t) x (z x)) ∧
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (N l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (Q t) x (z x)) ∧
      (∀ l e, l.length < m → ∀ t : I, ∀ {u v : EnergySpace},
        IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u)) ∧
      (∀ l e, l.length < m → ∀ t : I, ∀ {u v : EnergySpace},
        IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (N l t u) (N l t v+N (e::l) t u)) ∧
      (∀ α : List (Fin 3), α.length ≤ b → ∀ t,
        ‖M (α.map axis) t‖ ≤ D ∧ ‖N (α.map axis) t‖ ≤ D) ∧
      (b < m → bounds staticScalarFeedbackMap K) ∧ (b < m → bounds staticPressureFeedbackMap Q) := by
  obtain ⟨C₀,hC₀,hL₂⟩ := exists_physicalAcousticFeedback_timeL2_coefficient_bounds A
  obtain ⟨C₁,hC₁,hSup⟩ := exists_physicalAcousticFeedback_fixedSup_of_background A
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro T a R P hT hR hP b m hbm hb c γ v I hRange hv hc hγ U G E hU hG hU₀ hG₀ K Q M₀ B N D L bounds
  have hCont := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR m hv hc hγ U G
      (fun t l e hl => hU t l e (hl.trans_le (le_max_left _ _)))
      (fun t l e hl => hG t l e (hl.trans_le (le_max_left _ _))) hU₀ hG₀
  have hK : ∀ t, ContDiff ℝ ∞ (K t) := hCont.1.1
  have hQ : ∀ t, ContDiff ℝ ∞ (Q t) := hCont.2.1
  obtain ⟨M,hMR,hMP⟩ := exists_finite_spatialMultiplierTrace K hK hCont.1.2
  obtain ⟨Nop,hNR,hNP⟩ := exists_finite_spatialMultiplierTrace Q hQ hCont.2.2
  have hB (j : ℕ) : 1 ≤ B j := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize U (j+2)),
      norm_nonneg (spatialSobolevTraceSize G (j+1)),
      norm_nonneg (spatialSobolevTraceSize E j)]
  have hBackground (j : ℕ) (hj : j ≤ max m (b+2)) :=
    pressureBackground_derivative_norms_of_SobolevTrace j U G E
      (fun t l e hl => hU t l e (hl.trans_le (by omega)))
      (fun t l e hl => hG t l e (hl.trans_le (by omega))) hU₀ hG₀ hv hc hγ
  have hN (j : ℕ) : 0 < N j := mul_pos (by positivity) (zero_lt_one.trans_le (hB j))
  have hRead (j : ℕ) (hj : j ≤ max m (b+2)) (t : I) :
      (∀ k ≤ j+1, MemLp (iteratedFDeriv ℝ k (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ k (fun x => v (t,x))) 2 volume ≤ N j) ∧
      (∀ k ≤ j, MemLp (iteratedFDeriv ℝ k (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ k (fun x => c (t,x)-1)) 2 volume ≤ N j) ∧
      ∀ k ≤ j, MemLp (iteratedFDeriv ℝ k (fun x => γ (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ k (fun x => γ (t,x))) 2 volume ≤ N j := by
    have hJ := (hBackground j hj).2 t
    have h₃ : (3:ℝ)^j*B j ≤ N j := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)) (zero_le_one.trans (hB j))
    exact ⟨hJ.1,fun k hk => ⟨(hJ.2.1 k hk).1,(hJ.2.1 k hk).2.trans h₃⟩,
      fun k hk => ⟨(hJ.2.2 k hk).1,(hJ.2.2 k hk).2.trans h₃⟩⟩
  let q (t : ℝ) := projIcc 0 T hT t
  have hAE : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hAECoeff : ∀ᵐ t ∂timeMeasure T,
      let f (x : Space) := v (t,x)
      let g (x : Space) := c (t,x)
      let w (x : Space) := γ (t,x)
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ w ∧ (∀ x, g x ∈ Icc P⁻¹ P) ∧
      ∀ j, j = b ∨ j = m →
        (∀ k ≤ j+1, MemLp (iteratedFDeriv ℝ k f) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k f) 2 volume ≤ N j) ∧
        (∀ k ≤ j, MemLp (iteratedFDeriv ℝ k (fun x => g x-1)) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k (fun x => g x-1)) 2 volume ≤ N j) ∧
        ∀ k ≤ j, MemLp (iteratedFDeriv ℝ k w) 2 (volume : Measure Space) ∧
          lpNorm (iteratedFDeriv ℝ k w) 2 volume ≤ N j :=
    hAE.mono fun t ht => ⟨hv ⟨t,ht⟩,hc ⟨t,ht⟩,hγ ⟨t,ht⟩,hRange ⟨t,ht⟩,fun j hj => hRead j (by rcases hj with rfl | rfl <;> omega) ⟨t,ht⟩⟩
  have hKForm : ∀ᵐ t ∂timeMeasure T, K (q t) = (fun x => weightedVelocityAcousticSource a R c γ v (t,x)) :=
    hAE.mono fun t ht => by rw [show q t = (⟨t,ht⟩ : I) from projIcc_of_mem hT ht]
  have hQForm : ∀ᵐ t ∂timeMeasure T, Q (q t) = (fun x => weightedKineticPressureFeedback a R c v (t,x)) :=
    hAE.mono fun t ht => by rw [show q t = (⟨t,ht⟩ : I) from projIcc_of_mem hT ht]
  have hWeight : 0 ≤ |a| * (max 1 (R⁻¹))^(b+1)*(2:ℝ)^((b+1)^2) := by positivity
  have hK₀ (t : I) (α : List (Fin 3)) (hα : α.length ≤ b) (x : Space) :
      ‖orderedDerivative (α.map axis) (K t) x‖ ≤ D := by
    obtain ⟨h₁,h₂,h₃⟩ := hRead (b+2) (le_max_right _ _) t
    have h := hSup hR hP (hN (b+2)) (t:ℝ) c γ v b (hv t) (hc t) (hγ t) (hRange t)
      h₁ h₂ h₃ (K t) staticScalarFeedbackMap (.inr (.inr ⟨rfl,rfl⟩)) (hK t) α hα x
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_left ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖) hWeight) le_rfl)
  have hQ₀ (t : I) (α : List (Fin 3)) (hα : α.length ≤ b) (x : Space) :
      ‖orderedDerivative (α.map axis) (Q t) x‖ ≤ D := by
    obtain ⟨h₁,h₂,h₃⟩ := hRead (b+2) (le_max_right _ _) t
    have h := hSup hR hP (hN (b+2)) (t:ℝ) c γ v b (hv t) (hc t) (hγ t) (hRange t)
      h₁ h₂ h₃ (Q t) staticPressureFeedbackMap (.inl ⟨rfl,rfl⟩) (hQ t) α hα x
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_right ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖) hWeight) le_rfl)
  let t₀ : I := ⟨0,le_rfl,hT⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (hK₀ t₀ [] (Nat.zero_le _) 0)
  refine ⟨hK,hQ,M,Nop,hMR,hNR,hMP,hNP,?_,?_,?_⟩
  · intro α hα t
    have hl : (α.map axis).length ≤ m := by simpa only [List.length_map] using hα.trans hbm
    have hKM : MemLp (orderedDerivative (α.map axis) (K t)) ∞ (volume : Measure Space) :=
      memLp_top_of_bound (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ
        (α.map axis) (hK t).contDiffOn)).continuous.aestronglyMeasurable D
          (Filter.Eventually.of_forall (hK₀ t α hα))
    have hQM : MemLp (orderedDerivative (α.map axis) (Q t)) ∞ (volume : Measure Space) :=
      memLp_top_of_bound (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ
        (α.map axis) (hQ t).contDiffOn)).continuous.aestronglyMeasurable D
          (Filter.Eventually.of_forall (hQ₀ t α hα))
    exact ⟨spatialMultiplier_norm_le_of_ae_action hKM _ (hMR _ hl t) hD
      (Filter.Eventually.of_forall (hK₀ t α hα)),
      spatialMultiplier_norm_le_of_ae_action hQM _ (hNR _ hl t) hD
        (Filter.Eventually.of_forall (hQ₀ t α hα))⟩
  · intro hbm'
    exact hL₂ hR hP (hb hbm') hbm c γ v N hN hAECoeff staticScalarFeedbackMap (fun t => K (q t))
      (hKForm.mono fun _ h => .inr (.inr ⟨h,rfl⟩)) (fun t => hK (q t))
  · intro hbm'
    exact hL₂ hR hP (hb hbm') hbm c γ v N hN hAECoeff staticPressureFeedbackMap (fun t => Q (q t))
      (hQForm.mono fun _ h => .inl ⟨h,rfl⟩) (fun t => hQ (q t))

end ChaplyginBlowup.Acoustic
