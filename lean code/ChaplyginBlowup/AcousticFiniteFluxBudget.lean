import ChaplyginBlowup.AcousticFluxRemainderFromWords
import ChaplyginBlowup.AcousticFluxCoefficientTrace
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticOrderedKineticReadout

/-! Actual flux sources for (3.65) on the same ordered kinetic trace. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
private theorem projected_kineticTrace_for_flux {T : ℝ} (hT : 0 ≤ T) {n : ℕ}
    (W : List Space → Trace T EnergySpace)
    (V : List Space → Variables ℝ)
    (hW : ∀ s, HasSpatialWeakDerivativesTo n (fun l => W l s))
    (hV : ∀ l, MemLp (V l).kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hRep : ∀ l (s : Icc (0:ℝ) T), (fun x => (V l).kineticPair (s,x)) =ᵐ[volume] W l s)
    (L : AcousticFibre →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let U (l : List Space) := (L.compLpL 2 (volume : Measure Space)).compLpL 2 τ (traceToLp hT (W l))
    let u (l : List Space) (z : SpaceTime) := L ((V l).kineticPair z)
    HasTimeL2SpatialWeakDerivativesTo n U ∧
    (∀ᵐ t ∂τ, ∀ w : List (Fin 3), w.length ≤ n →
      (U (w.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (w.map axis) (t,x)) ∧
    (∀ l, AEStronglyMeasurable (u l) μ) ∧
    ∀ k ≤ n, ‖timeSpatialWordControl U k‖ ≤
      (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖) := by
  intro τ μ U u
  let A := L.compLpL 2 (volume : Measure Space)
  let B := A.compLpL 2 τ
  let X (l : List Space) := traceToLp hT (W l)
  obtain ⟨hX,hCap⟩ := predecessor_traceToLp_spatialWord_bound hT W hW
  have hB : ‖B‖ ≤ 1 := A.norm_compLpL_le.trans (L.norm_compLpL_le.trans hL)
  have hU : HasTimeL2SpatialWeakDerivativesTo n U :=
    hX.map A (fun _ _ _ h => h.compLpL L)
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hEach (w : List (Fin 3)) : ∀ᵐ t ∂τ,
      (U (w.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (w.map axis) (t,x) := by
    let l := w.map axis
    filter_upwards [A.coeFn_compLpL (X l),traceToLp_ae hT (W l),hTime] with t hUt hXt ht
    let s : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
    change U l t = A (X l t) at hUt
    change X l t = W l (projIcc 0 T hT t) at hXt
    rw [projIcc_of_mem hT s.property] at hXt
    change ∀ᵐ x ∂(volume : Measure Space), U l t x = u l (t,x)
    rw [hUt,hXt]
    filter_upwards [L.coeFn_compLpL (W l s),hRep l s] with x h₁ h₂
    change A (W l s) x = L (W l s x) at h₁
    exact h₁.trans (congrArg L h₂.symm)
  refine ⟨hU,(ae_all_iff.mpr hEach).mono (fun t ht w _ => ht w),
    fun l => (L.comp_memLp' (hV l)).1,?_⟩
  intro k hk
  apply norm_timeSpatialWordControl_le_of_wordNorm U k (by positivity)
  intro j hj w
  have hPoint : ‖U ((List.ofFn w).map axis)‖ ≤ ‖X ((List.ofFn w).map axis)‖ := by
    change ‖B (X ((List.ofFn w).map axis))‖ ≤ _
    simpa only [one_mul] using B.le_of_opNorm_le hB (X ((List.ofFn w).map axis))
  exact hPoint.trans ((hCap k hk).2 (List.ofFn w) (by simpa only [List.length_ofFn] using hj))

set_option maxHeartbeats 26000000 in
/-- The lower flux sources in the acoustic energy estimate use the
original kinetic representatives. At order `n+1`, the high coefficient
norm multiplies the fixed-low trace, and the other trace stops at `n`. -/
theorem exists_weakAcousticFluxRemainders_bound_of_kineticTrace_contDiffOne :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P) {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space}
      (B W : List Space → Trace T EnergySpace) (U : List Space → Variables ℝ),
    let I := Icc (0:ℝ) T
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let μ := (timeMeasure T).prod (volume : Measure Space)
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) O) →
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) O) →
    (∀ (j : Fin 3) (k : List Space), k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z j)) O) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s, HasSpatialWeakDerivativesTo (n+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, HasSpatialWeakDerivativesTo n (fun l => W l s)) →
    (∀ l, MemLp (U l).kineticPair 2 μ) →
    (∀ l (s : I), (fun x => (U l).kineticPair (s,x)) =ᵐ[volume] W l s) →
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let S (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
    let K := (2:ℝ)^(n+2)*C*(A (n+2)*S b + A b*S n)
    ∀ i : Fin (n+1) → Fin 3,
    let H (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
    let e := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
    (MemLp H 2 μ ∧ lpNorm H 2 μ ≤ 12*K) ∧ (MemLp e 2 μ ∧ lpNorm e 2 μ ≤ 6*K) := by
  obtain ⟨C,hC,hRem⟩ := exists_weakFluxDerivativeRemainder_L2_bound_of_contDiffOne_words
  refine ⟨C,hC,?_⟩
  intro T P hT hP n b hb hbn c v B W U I O μ hcWords hρWords hvWords hcS hvS hRange hB hB₀ hW hU hRep A S K i H e
  let F₀ := WithLp.fstL 2 ℝ ℝ Space
  let D (j : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  let F₁ (j : Fin 3) := (D j).comp (WithLp.sndL 2 ℝ ℝ Space)
  have hF₀ : ‖F₀‖ ≤ 1 := F₀.opNorm_le_bound zero_le_one fun z => by
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hF₁ (j : Fin 3) : ‖F₁ j‖ ≤ 1 := (F₁ j).opNorm_le_bound zero_le_one fun z => by
    change ‖z.snd j‖ ≤ 1*‖z‖
    simpa only [one_mul] using (PiLp.norm_apply_le z.snd j).trans
      (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z)
  have hCap := acousticFluxCoefficient_words_of_finite_background hP B hB hB₀ hcS hvS hRange
  have hb' : b ≤ n+2 := hbn.trans (by omega)
  have hLow := hCap b (by omega) hb'
  have hHigh := hCap (n+2) (by omega) le_rfl
  have hc₀ (s : I) (x : Space) : c (s,x) ≠ 0 :=
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange s x).1).ne'
  have hPart (d : Fin 3) (a : SpaceTime → ℝ) (far : ℝ)
      (ha : ∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
        (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) O)
      (haS : ∀ s : I, ContDiff ℝ ∞ (fun x => a (s,x)))
      (hLowW : ∀ (s : I) (w : List (Fin 3)), w.length ≤ b →
        lpNorm (orderedDerivative (w.map axis) (fun x => a (s,x)-far)) 2 volume ≤ A b)
      (hHighW : ∀ (s : I) (w : List (Fin 3)), w.length ≤ n+2 →
        MemLp (orderedDerivative (w.map axis) (fun x => a (s,x)-far)) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (w.map axis) (fun x => a (s,x)-far)) 2 volume ≤ A (n+2))
      (L : AcousticFibre →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
      let J := weakFluxDerivativeRemainder i (axis d) a (fun l z => L ((U l).kineticPair z))
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ K := by
    intro J
    let τ := timeMeasure T
    let X (l : List Space) := (L.compLpL 2 (volume : Measure Space)).compLpL 2 τ (traceToLp hT.le (W l))
    obtain ⟨hX,hXRep,hXm,hNorm⟩ := projected_kineticTrace_for_flux hT.le W U hW hU hRep L hL
    obtain ⟨hm,hbd⟩ := hRem hT.le hb hbn i d a far (fun l z => L ((U l).kineticPair z)) X
      ha haS hX hXRep (fun l _ => hXm _) hLow.1 hHigh.1.le (fun s => ⟨hLowW s,hHighW s⟩)
    refine ⟨hm,hbd.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (hNorm b hbn) hHigh.1.le)
      (mul_le_mul_of_nonneg_left (hNorm n le_rfl) hLow.1.le)
  apply weakAcousticFluxRemainder_L2_bounds i c v U
  · intro d
    exact hPart d (fun z => (c z)^3) 1 hcWords (fun s => (hcS s).pow 3)
      (fun s w hw => ((hLow.2 s w hw).1).2) (fun s w hw => (hHigh.2 s w hw).1) F₀ hF₀
  · intro d j
    exact hPart d (fun z => v z j) 0 (hvWords j)
      (fun s => (D j).contDiff.comp (hvS s))
      (fun s w hw => by simpa only [sub_zero] using ((hLow.2 s w hw).2.2 j).2)
      (fun s w hw => by simpa only [sub_zero] using (hHigh.2 s w hw).2.2 j) (F₁ j) (hF₁ j)
  · intro d
    exact hPart d (fun z => (c z)⁻¹) 1 hρWords (fun s => (hcS s).inv (hc₀ s))
      (fun s w hw => ((hLow.2 s w hw).2.1).2) (fun s w hw => (hHigh.2 s w hw).2.1) (F₁ d) (hF₁ d)
  · intro d
    exact hPart d (fun z => v z d) 0 (hvWords d)
      (fun s => (D d).contDiff.comp (hvS s))
      (fun s w hw => by simpa only [sub_zero] using ((hLow.2 s w hw).2.2 d).2)
      (fun s w hw => by simpa only [sub_zero] using (hHigh.2 s w hw).2.2 d) F₀ hF₀


theorem exists_weakAcousticFluxRemainders_bound_of_kineticTrace :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T P : ℝ} (hT : 0 < T) (hP : 2 ≤ P) {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space}
      (B W : List Space → Trace T EnergySpace) (U : List Space → Variables ℝ),
    let I := Icc (0:ℝ) T
    let O := Prod.fst ⁻¹' Ioo (0:ℝ) T
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s, HasSpatialWeakDerivativesTo (n+2) (fun l => B l s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, HasSpatialWeakDerivativesTo n (fun l => W l s)) →
    (∀ l, MemLp (U l).kineticPair 2 μ) →
    (∀ l (s : I), (fun x => (U l).kineticPair (s,x)) =ᵐ[volume] W l s) →
    let A (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
    let S (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
    let K := (2:ℝ)^(n+2)*C*(A (n+2)*S b + A b*S n)
    ∀ i : Fin (n+1) → Fin 3,
    let H (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
    let e := ∑ d : Fin 3, vectorFluxDerivativeRemainder i d d c v U
    (MemLp H 2 μ ∧ lpNorm H 2 μ ≤ 12*K) ∧ (MemLp e 2 μ ∧ lpNorm e 2 μ ≤ 6*K) := by
  obtain ⟨C,hC,hBound⟩ := exists_weakAcousticFluxRemainders_bound_of_kineticTrace_contDiffOne
  refine ⟨C,hC,?_⟩
  intro T P hT hP n b hb hbn c v B W U I O μ hc hv hcS hvS hRange
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have hρ := hc.inv (fun z hz =>
    ((inv_pos.mpr (zero_lt_two.trans_le hP)).trans_le (hRange ⟨z.1,Ioo_subset_Icc_self hz⟩ z.2).1).ne')
  exact hBound hT hP hb hbn B W U
    (fun k _ => (orderedDerivative_contDiffOn hO _ (hc.pow 3)).of_le (by simp))
    (fun k _ => (orderedDerivative_contDiffOn hO _ hρ).of_le (by simp))
    (fun j k _ => (orderedDerivative_contDiffOn hO _
      ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv)).of_le (by simp))
    hcS hvS hRange

end ChaplyginBlowup.Acoustic
