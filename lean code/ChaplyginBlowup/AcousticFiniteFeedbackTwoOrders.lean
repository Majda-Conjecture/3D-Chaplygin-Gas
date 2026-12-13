import ChaplyginBlowup.AcousticFiniteFeedbackUniformBudget
import ChaplyginBlowup.AcousticFiniteRawSobolev

/-! Estimate the two feedback products in the raw pressure source
at the fixed order and at the preceding order of the same solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 26000000 in
theorem exists_finiteRawPressure_Sobolev_twoOrders_of_feedback_norms
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T κ a R : ℝ} (hT : 0 < T) (_hR : 0 < R) {b m : ℕ}, (b < m → 4 ≤ b) → b ≤ m →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {H : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {p : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T m κ ρ hρ H S p),
    ∀ {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space},
    (∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0) →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) →
    ∀ (J : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo m J →
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let U₂ (l : List Space) := traceToLp hT.le (U l)
    let W₂ (l : List Space) := traceToLp hT.le (W l)
    let r := projIcc 0 T hT.le
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U₂ [] t x = u (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((W₂ [] t x).fst,(W₂ [] t x).snd)) →
    ∀ (_hK : ∀ t, ContDiff ℝ ∞ (K t)) (_hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (M N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace)),
    (∀ l e, l.length < m → ∀ t : I, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u)) →
    (∀ l e, l.length < m → ∀ t : I, ∀ {u v : EnergySpace},
      IsSpatialWeakDerivative e u v →
      IsSpatialWeakDerivative e (N l t u) (N l t v+N (e::l) t u)) →
    (∀ l : List Space, l.length ≤ m → ∀ t z,
      (M l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (K t) x (z x)) →
    (∀ l : List Space, l.length ≤ m → ∀ t z,
      (N l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (Q t) x (z x)) →
    ∀ {D B₀ B₁ : ℝ}, 0 ≤ D → 0 < B₀ → 0 ≤ B₁ →
    (∀ α : List (Fin 3), α.length ≤ b → ∀ t,
      ‖M (α.map axis) t‖ ≤ D ∧ ‖N (α.map axis) t‖ ≤ D) →
    let bounds (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
        (A : I → Space → AcousticFibre →L[ℝ] AcousticFibre) :=
      ∀ᵐ t ∂τ,
        let g (l : List Space) := orderedDerivative l
          (fun x => hilbertOperatorEntries B (A (r t) x-M (conjugatingLogGradient a R x)))
        (∀ l : List Space, l.length ≤ m → MemLp (g l) 2 (volume : Measure Space)) ∧
        (∀ α : List (Fin 3), α.length ≤ b → lpNorm (g (α.map axis)) 2 volume ≤ B₀) ∧
        ∀ α : List (Fin 3), α.length ≤ m → lpNorm (g (α.map axis)) 2 volume ≤ B₁
    (b < m → bounds staticScalarFeedbackMap K) → (b < m → bounds staticPressureFeedbackMap Q) →
    let V (j : ℕ) := Real.sqrt T*‖coupledSobolevTraceSize j U W‖
    let L := ‖acousticVectorInsert‖+1
    let L₀ := D*‖acousticVectorInsert‖+D
    let C₀ := C*‖hilbertMatrixAction B‖
    let E := max ‖staticScalarFeedbackMap‖ ‖staticPressureFeedbackMap‖*
      (|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    let S₀ := (3:ℝ)^(b+1)*(L*V b)
    let S₁ := (3:ℝ)^(m+1)*(L*V m)
    let D₀ := 2*((2:ℝ)^b*D*S₀)
    let D₁ := 2*((2:ℝ)^m*((D+C₀*B₀+E)*S₁+C₀*B₁*S₀))
    labelTimeSobolevNorm Y.raw b ≤ (2:ℝ)^b*(‖acousticVectorL2‖*
      (weightedInverseSourceSobolevNorm J b+L₀*V b+D₀)) ∧
    labelTimeSobolevNorm Y.raw m ≤ (2:ℝ)^m*(‖acousticVectorL2‖*
      (weightedInverseSourceSobolevNorm J m+L₀*V m+D₁)) := by
  obtain ⟨C,hC,hComm⟩ := exists_finiteAcousticFeedback_timeL2Comm_through_order B
  refine ⟨C,hC,?_⟩
  intro T κ a R hT hR b m hb hbm ρ hρ H S p Y c γ f v u F hc U W hU hW J hJ
    τ I U₂ W₂ r K Q hu hJBase hRaw hK hQ M N hM hN hMR hNR
    D B₀ B₁ hD hB₀ hB₁ hLow bounds hCoeffK hCoeffQ V L L₀ C₀ E S₀ S₁ D₀ D₁
  let A (l : List Space) := acousticVectorInsert.compLpL 2 τ (U₂ l)
  have hU₂ := predecessor_traceToLp_spatialWord_bound hT.le U hU
  have hW₂ := predecessor_traceToLp_spatialWord_bound hT.le W hW
  have hA : HasTimeL2SpatialWeakDerivativesTo m A := hU₂.1.map acousticVectorInsert
    (fun _ _ _ h => IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) h
      (energyPairMap.comp (inr ℝ ℝ Space)))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hV (k : ℕ) : 0 ≤ V k := by dsimp only [V]; positivity
  have hS₀ : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have hS₁ : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hC₀ : 0 ≤ C₀ := mul_nonneg hC.le (norm_nonneg (hilbertMatrixAction B))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hAControl {k ℓ : ℕ} (hkℓ : k ≤ ℓ) (hℓ : ℓ ≤ m) :
      ‖timeSpatialWordControl A k‖ ≤ (3:ℝ)^(ℓ+1)*(L*V ℓ) := by
    have hWords : ‖timeSpatialWordControl A k‖ ≤ (3:ℝ)^(k+1)*(L*V ℓ) := by
      apply norm_timeSpatialWordControl_le_of_wordNorm _ _ (mul_nonneg hL (hV ℓ))
      intro j hj α
      let l := (List.ofFn α).map axis
      have hUWord := (hU₂.2 ℓ hℓ).2 (List.ofFn α)
        (by simpa only [List.length_ofFn] using hj.trans hkℓ)
      change ‖A l‖ ≤ _
      have hAWord := ((acousticVectorInsert.compLpL 2 τ).le_of_opNorm_le
        acousticVectorInsert.norm_compLpL_le (U₂ l))
      have hComp := (norms_le_coupledSobolevTraceSize ℓ U W).1
      exact hAWord.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (hUWord.trans (mul_le_mul_of_nonneg_left hComp (Real.sqrt_nonneg _))) (norm_nonneg _) hL)
    exact hWords.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkℓ)) (mul_nonneg hL (hV ℓ)))
  have hWControl {k ℓ : ℕ} (hkℓ : k ≤ ℓ) (hℓ : ℓ ≤ m) :
      ‖timeSpatialWordControl W₂ k‖ ≤ (3:ℝ)^(ℓ+1)*(L*V ℓ) := by
    have hWords : ‖timeSpatialWordControl W₂ k‖ ≤ (3:ℝ)^(k+1)*(L*V ℓ) := by
      apply norm_timeSpatialWordControl_le_of_wordNorm _ _ (mul_nonneg hL (hV ℓ))
      intro j hj α
      have hWWord := (hW₂.2 ℓ hℓ).2 (List.ofFn α)
        (by simpa only [List.length_ofFn] using hj.trans hkℓ)
      have hComp := (norms_le_coupledSobolevTraceSize ℓ U W).2
      have hL₁ : 1 ≤ L := le_add_of_nonneg_left (norm_nonneg acousticVectorInsert)
      exact hWWord.trans ((mul_le_mul_of_nonneg_left hComp (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_left (hV ℓ) hL₁))
    exact hWords.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkℓ)) (mul_nonneg hL (hV ℓ)))
  have hLowK : ∀ᵐ t ∂τ, ∀ α : List (Fin 3), α ≠ [] → α.length ≤ b →
      ‖M (α.map axis) (r t)‖ ≤ D :=
    Eventually.of_forall (fun t α _ hα => (hLow α hα (r t)).1)
  have hLowQ : ∀ᵐ t ∂τ, ∀ α : List (Fin 3), α ≠ [] → α.length ≤ b →
      ‖N (α.map axis) (r t)‖ ≤ D :=
    Eventually.of_forall (fun t α _ hα => (hLow α hα (r t)).2)
  have hKBounds := hComm (a := a) hR hb hbm staticScalarFeedbackMap (fun t => K (r t))
    (fun t => hK (r t)) (fun t l => M l (r t)) (fun t l hl z => hMR l hl (r t) z)
    A hA hD hB₀ hB₁ hS₀ hS₁ hLowK hCoeffK
    (hAControl le_rfl hbm) (fun j hj => hAControl hj le_rfl)
  have hQBounds := hComm (a := a) hR hb hbm staticPressureFeedbackMap (fun t => Q (r t))
    (fun t => hQ (r t)) (fun t l => N l (r t)) (fun t l hl z => hNR l hl (r t) z)
    W₂ hW₂.1 hD hB₀ hB₁ hS₀ hS₁ hLowQ hCoeffQ
    (hWControl le_rfl hbm) (fun j hj => hWControl hj le_rfl)
  have hRawBound (k : ℕ) (hk : k ≤ m) {D' : ℝ} (hD' : 0 ≤ D') :=
    Y.raw_Sobolev_le_of_original_source (a := a) (R := R) (D := D') hT hD' hk hc U W hU hW J hJ
      hu hJBase hRaw M N hM hN (hMR [] (Nat.zero_le _)) (hNR [] (Nat.zero_le _)) hD hD
      (fun t => (hLow [] (Nat.zero_le _) t).1) (fun t => (hLow [] (Nat.zero_le _) t).2)
  constructor
  · apply hRawBound b hbm (D' := D₀) (by dsimp only [D₀]; positivity)
    intro k hk α
    have hα : (List.ofFn α).length ≤ b := by simpa only [List.length_ofFn] using hk
    obtain ⟨g₁,hg₁,hg₁N⟩ := hKBounds.1 (List.ofFn α) hα
    obtain ⟨g₂,hg₂,hg₂N⟩ := hQBounds.1 (List.ofFn α) hα
    exact ⟨g₁,g₂,hg₁,hg₂,(add_le_add hg₁N hg₂N).trans_eq (by dsimp only [D₀]; ring)⟩
  · apply hRawBound m le_rfl (D' := D₁) (by dsimp only [D₁]; positivity)
    intro k hk α
    have hα : (List.ofFn α).length ≤ m := by simpa only [List.length_ofFn] using hk
    obtain ⟨g₁,hg₁,hg₁N⟩ := hKBounds.2 (List.ofFn α) hα
    obtain ⟨g₂,hg₂,hg₂N⟩ := hQBounds.2 (List.ofFn α) hα
    have hStatic₁ : ‖staticScalarFeedbackMap‖*(|a| * (max 1 (R⁻¹))^(m+1)*
        (2:ℝ)^((m+1)^2)) ≤ E := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hStatic₂ : ‖staticPressureFeedbackMap‖*(|a| * (max 1 (R⁻¹))^(m+1)*
        (2:ℝ)^((m+1)^2)) ≤ E := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    let Dmax := (2:ℝ)^m*((D+C₀*B₀+E)*S₁+C₀*B₁*S₀)
    have hEach {e : ℝ} (he : e ≤ E) :
        (2:ℝ)^m*((D+C₀*B₀+e)*S₁+C₀*B₁*S₀) ≤ Dmax :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl (D+C₀*B₀)) he) hS₁) le_rfl) (pow_nonneg zero_le_two _)
    have h₁ : ‖g₁‖ ≤ Dmax := hg₁N.trans (hEach hStatic₁)
    have h₂ : ‖g₂‖ ≤ Dmax := hg₂N.trans (hEach hStatic₂)
    refine ⟨g₁,g₂,hg₁,hg₂,(add_le_add h₁ h₂).trans_eq ?_⟩
    change Dmax+Dmax = 2*Dmax
    exact (two_mul Dmax).symm

end ChaplyginBlowup.Acoustic
