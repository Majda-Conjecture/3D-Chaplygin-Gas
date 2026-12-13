import ChaplyginBlowup.AcousticFixedSoundRatioTrace
import ChaplyginBlowup.AcousticPredecessorBesselInputs

/-! The actual fixed-order acoustic and velocity inputs to the Jacobi
regular source, with the zeroth fields of the original weak splitting. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 20500000 in
theorem PhysicalInverseSpatialReadout.exists_fixedBesselInputs_timeJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∀ (Z₀ H₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q₀ i t x = Y.state.q (t,x) i) →
    let L := complexifySpatialL2.compLpL 2 τ
    ∃ (Z H : List Space → TimeL2 T Sobolev.SpatialL2) (Q U : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
      Z [] = L Z₀ ∧ H [] = L H₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (J.velocity (t,x) i:ℂ)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n H ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖Z (w.map axis)‖ ≤ P^d*prev.sobolevSize n ∧
        ‖H (w.map axis)‖ ≤ P^d*prev.sobolevSize n ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ P^d*prev.sobolevSize n ∧ ‖U i (w.map axis)‖ ≤ P^d*prev.sobolevSize n := by
  obtain ⟨dRatio,hRatio⟩ := PhysicalInverseSpatialReadout.exists_fixedSoundRatioTrace A b a₀
  obtain ⟨dPower,hPower⟩ := PhysicalInverseSpatialReadout.exists_fixedSoundPowerTrace A b a₀ 1 (Or.inr rfl)
  let k := max dRatio dPower
  refine ⟨a₀+k,?_⟩
  intro T P hT hP hT₀ n hn c β f X v F G J Y prev I τ hc hv hRange Bg hBg hBg₀ hLow Z₀ H₀ Q₀ hZ hH hQ L
  obtain ⟨B,hB,hBzero,hBrep,hBnorm⟩ := hRatio hT hP hn J Y prev hc hv hRange Bg hBg hBg₀ hLow
  obtain ⟨E,hE,hEzero,hErep,hEnorm⟩ := hPower hT hP hn J Y prev hc hv hRange Bg hBg hBg₀ hLow
  let L₀ := Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ Space)
  let L₁ (i : Fin 3) := Complex.ofRealCLM.comp ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  have hL₀ : ‖L₀‖ ≤ 1 := by
    apply L₀.opNorm_le_bound zero_le_one
    intro x
    change ‖(x.fst:ℂ)‖ ≤ 1*‖x‖
    simpa only [Complex.norm_real,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) x
  have hL₁ (i : Fin 3) : ‖L₁ i‖ ≤ 1 := by
    apply (L₁ i).opNorm_le_bound zero_le_one
    intro x
    change ‖(x.snd i:ℂ)‖ ≤ 1*‖x‖
    simpa only [Complex.norm_real,one_mul] using
      (PiLp.norm_apply_le x.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x)
  have hRatioRep (t : I) : ∀ᵐ x ∂(volume : Measure Space), L₀ (B [] t x) = (c (t,x)*Y.state.p (t,x):ℝ) :=
    (hBrep t).mono fun x h => by rw [h]; rfl
  have hPowerRep (t : I) : ∀ᵐ x ∂(volume : Measure Space), L₀ (E [] t x) = (c (t,x)^3*Y.state.p (t,x):ℝ) :=
    (hErep t).mono fun x h => by rw [h,if_neg (by norm_num : (1:ℝ) ≠ -1)]; rfl
  have hGradRep (i : Fin 3) (t : I) : ∀ᵐ x ∂(volume : Measure Space), L₁ i (B [] t x) = (Y.state.q (t,x) i:ℂ) :=
    (hBrep t).mono fun x h => by rw [h]; rfl
  obtain ⟨Z,hZ₀,hZw,hZn⟩ :=
    exists_predecessorSoundComponent_timeJets hT B hB L₀ hL₀ (fun z => c z*Y.state.p z) Z₀ hRatioRep hZ
  obtain ⟨H,hH₀,hHw,hHn⟩ :=
    exists_predecessorSoundComponent_timeJets hT E hE L₀ hL₀ (fun z => c z^3*Y.state.p z) H₀ hPowerRep hH
  choose Q hQ₀ hQw hQn using fun i =>
    exists_predecessorSoundComponent_timeJets hT B hB (L₁ i) (hL₁ i) (fun z => Y.state.q z i) (Q₀ i) (hGradRep i) (hQ i)
  have hVelocity : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (prev.velocity []) t x = J.velocity (t,x) := by
    filter_upwards [traceToLp_ae hT.le (prev.velocity []), prev.velocity_ae] with t hh hu
    simpa only [← hh] using hu
  obtain ⟨U,hUw,hU₀,hUn⟩ := exists_predecessorVelocity_timeJets hT.le J.velocity prev.velocity prev.velocity_spatial hVelocity
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hPrev := prev.traceNorms_le_sobolevSize n
  have hPrev₀ : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans hPrev.1
  have hBound (d₀ : ℕ) (hd : d₀ ≤ k) {x : ℝ} (hx : 0 ≤ x) (hxN : x ≤ P^d₀*prev.sobolevSize n) :
      Real.sqrt T*x ≤ P^(a₀+k)*prev.sobolevSize n := calc
    _ ≤ P^a₀*(P^d₀*prev.sobolevSize n) := mul_le_mul hT₀ hxN hx (pow_nonneg hP₀ _)
    _ ≤ P^a₀*(P^k*prev.sobolevSize n) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hd) hPrev₀) (pow_nonneg hP₀ _)
    _ = _ := by rw [← mul_assoc,← pow_add]
  have hOne : ‖spatialSobolevTraceSize prev.velocity n‖ ≤ P^0*prev.sobolevSize n := by
    simpa only [pow_zero,one_mul] using hPrev.1
  refine ⟨Z,H,Q,U,hZ₀,hH₀,hQ₀,hU₀,hZw,hHw,hQw,hUw,?_⟩
  intro w hw
  have hb₀ := hBound dRatio (le_max_left _ _) (norm_nonneg _) hBnorm
  exact ⟨(hZn n w hw).trans hb₀,(hHn n w hw).trans (hBound dPower (le_max_right _ _) (norm_nonneg _) hEnorm),
    fun i => ⟨(hQn i n w hw).trans hb₀,(hUn i n le_rfl w hw).trans (hBound 0 (Nat.zero_le _) (norm_nonneg _) hOne)⟩⟩

end ChaplyginBlowup.Acoustic
