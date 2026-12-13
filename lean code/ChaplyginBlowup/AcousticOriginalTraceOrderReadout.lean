import ChaplyginBlowup.AcousticFiniteKineticFromBackground
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.WeightedInverseSameSolutionOutput

/-! Passage between the two acoustic scalar conventions in the actual
same-solution order estimate. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

private theorem coupledTraceNorm_le_sobolevSize
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}
    {n : ℕ} (Q : PhysicalInverseSpatialReadout J Y n) (k : ℕ) :
    ‖coupledSobolevTraceSize k Q.velocity Q.acoustic‖ ≤ Q.sobolevSize k := by
  unfold PhysicalInverseSpatialReadout.sobolevSize weightedInversePhysicalSobolevNorm
  exact (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_nonneg _))
      (labelTimeSobolevNorm_nonneg _ _)))

/-- The velocity and acoustic parts of the physical norm at a common order. -/
theorem PhysicalInverseSpatialReadout.traceNorms_le_sobolevSize
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}
    {n : ℕ} (Q : PhysicalInverseSpatialReadout J Y n) (k : ℕ) :
    ‖spatialSobolevTraceSize Q.velocity k‖ ≤ Q.sobolevSize k ∧
      ‖spatialSobolevTraceSize Q.acoustic k‖ ≤ Q.sobolevSize k := by
  obtain ⟨hU,hW⟩ := norms_le_coupledSobolevTraceSize k Q.velocity Q.acoustic
  exact ⟨hU.trans (coupledTraceNorm_le_sobolevSize Q k),hW.trans (coupledTraceNorm_le_sobolevSize Q k)⟩

/-- All spatial words shared with a finite readout are equal when the
recovered velocity trace represents its original `J.velocity`. -/
theorem PhysicalInverseSpatialReadout.velocity_words_eq_of_original_trace
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}
    {n m : ℕ} (Q : PhysicalInverseSpatialReadout J Y n)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      traceToLp hT.le (U []) t x = J.velocity (t,x)) :
    ∀ l, l.length ≤ m → l.length ≤ n → U l = Q.velocity l := by
  have hBase : U [] = Q.velocity [] := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [hU₀,Q.velocity_ae] with t ht hQt
    apply Lp.ext
    filter_upwards [ht,hQt] with x hx hQx
    exact hx.trans hQx.symm
  intro l hm hn
  apply ContinuousMap.ext
  intro t
  exact (hU t).eq_of_base (Q.velocity_spatial t)
    (congrArg (fun W : Trace T SpatialL2 => W t) hBase) l hm hn

/-- The recovered velocity uses the predecessor's fixed-order norm
on all shared derivatives. This is applied at both the base and predecessor orders. -/
theorem PhysicalInverseSpatialReadout.velocity_norm_le_of_original_trace
    {T : ℝ} {hT : 0 < T} {X v K : SpaceTime → Space}
    {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    {J : OrdinaryJacobiSolution X v ρ β F} {Y : AcousticDriveSolution T hT c v f K}
    {n m k : ℕ} (Q : PhysicalInverseSpatialReadout J Y n) (hm : k ≤ m) (hn : k ≤ n)
    (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      traceToLp hT.le (U []) t x = J.velocity (t,x)) :
    ‖spatialSobolevTraceSize U k‖ ≤ (2:ℝ)^k*Q.sobolevSize k := by
  have hNorm := (Q.traceNorms_le_sobolevSize k).1
  apply spatialSobolevTraceSize_le_of_wordBounds k U ((norm_nonneg _).trans hNorm)
  intro j hj i
  have hLen : ((List.ofFn i).map axis).length ≤ k := by simpa only [List.length_map,List.length_ofFn] using hj
  rw [Q.velocity_words_eq_of_original_trace U hU hU₀ _ (hLen.trans hm) (hLen.trans hn)]
  exact (norm_coordinate_traceWord_le_sobolevTraceSize Q.velocity hj i).trans hNorm

set_option maxHeartbeats 12500000 in
/-- Bound the actual ordered `c⁻²σ` and `∇ψ` by the fixed-base and
predecessor norms of the very same original pair of solutions. The
conversion is performed at the fixed base order for the low estimate. -/
theorem PhysicalInverseSpatialReadout.exists_kineticTrace_predecessor_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d dLow : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ {X v K : SpaceTime → Space} {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
      (J : OrdinaryJacobiSolution X v ρ β F) (Y : AcousticDriveSolution T hT c v f K)
      (base : PhysicalInverseSpatialReadout J Y b) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    ∀ {γ : SpaceTime → ℝ},
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B W : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ s, HasSpatialWeakDerivativesTo (max (n+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (n+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo n (fun j => W j s)) → W [] = Y.energyTrace →
    ∀ src : List Space → TimeL2 T EnergySpace,
    let S := weightedInverseSourceSobolevNorm src
    base.sobolevSize b ≤ P^a₀*S b →
    ‖spatialSobolevTraceSize W b‖ ≤ P^dLow*S b ∧
      ‖spatialSobolevTraceSize W n‖ ≤
        P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^4)*
          (prev.sobolevSize n+weightedInverseBackgroundSobolevNorm n B Γ E*S b) := by
  obtain ⟨d,hd,hCompare⟩ := exists_soundSquarePair_finiteSobolev_bounds_of_background basis b a₀ (by omega)
    4 (by decide)
  let e := Real.exp ((d:ℝ)*((b:ℝ)+1)^4)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt e (by norm_num : (1:ℝ) < 2)
  refine ⟨d+a₀,d*(b+1)+k+a₀,?_⟩
  intro T P hT hP n hbn X v K ρ β c f F J Y base prev I γ hRange hc hv hγ B W Γ E
    hB hΓ hB₀ hΓ₀ hBLo hW hW₀ src S hBase
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hPone : 1 ≤ P := one_le_two.trans hP
  have hcPos (s : I) (x : Space) : 0 < c (s,x) := (inv_pos.mpr hPpos).trans_le (hRange s x).1
  have hC (s : I) (x : Space) : c (s,x) ≠ 0 := (hcPos s x).ne'
  have hBnonneg (j : ℕ) : 0 ≤ weightedInverseBackgroundSobolevNorm j B Γ E := by
    unfold weightedInverseBackgroundSobolevNorm
    positivity
  have hBLo' : (3:ℝ)^(b+2)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : b+2 ≤ b+3)) (hBnonneg _)).trans hBLo
  obtain ⟨hLow,_⟩ := hCompare (q := -2) hT.le hP (Or.inr rfl) (m := b) le_rfl c γ v hRange hv hc hγ B Γ E
    (fun s l e hl => hB s l e (by omega)) (fun s l e hl => hΓ s l e (by omega)) hB₀ hΓ₀ hBLo'
    base.velocity base.acoustic W base.acoustic_spatial
    (fun s l e hl => hW s l e (hl.trans_le hbn))
    (by simpa only [hW₀] using
      (Y.kineticTrace_eq_soundPowerMultiplier (base.acoustic []) (fun s x => (hcPos s x).le) base.acoustic_rep))
  obtain ⟨_,hHigh⟩ := hCompare (q := -2) hT.le hP (Or.inr rfl) (m := n) hbn c γ v hRange hv hc hγ B Γ E hB hΓ hB₀ hΓ₀ hBLo'
    prev.velocity prev.acoustic W prev.acoustic_spatial hW
    (by simpa only [hW₀] using
      (Y.kineticTrace_eq_soundPowerMultiplier (prev.acoustic []) (fun s x => (hcPos s x).le) prev.acoustic_rep))
  have hPrevBase : prev.sobolevSize b ≤ P^a₀*S b := by
    rw [prev.sobolevSize_eq base hbn le_rfl hC]
    exact hBase
  constructor
  · refine ((norms_le_coupledSobolevTraceSize b base.velocity W).2.trans hLow).trans ?_
    change P^(d*(b+1))*e*‖coupledSobolevTraceSize b base.velocity base.acoustic‖ ≤ _
    have heP := hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
    calc
      _ ≤ P^(d*(b+1))*P^k*(P^a₀*S b) := mul_le_mul
        (mul_le_mul_of_nonneg_left heP (pow_nonneg hPpos.le _)) ((coupledTraceNorm_le_sobolevSize base b).trans hBase)
        (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add,pow_add]; ring
  · refine ((norms_le_coupledSobolevTraceSize n prev.velocity W).2.trans hHigh).trans ?_
    let Bn := weightedInverseBackgroundSobolevNorm n B Γ E
    let M := P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^4)
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (coupledTraceNorm_le_sobolevSize prev n)
    have hSn : 0 ≤ S b := weightedInverseSourceSobolevNorm_nonneg src b
    have hScale : 1 ≤ P^a₀ := one_le_pow₀ hPone
    calc
      _ ≤ M*(prev.sobolevSize n+Bn*(P^a₀*S b)) :=
        mul_le_mul_of_nonneg_left (add_le_add (coupledTraceNorm_le_sobolevSize prev n)
          (mul_le_mul_of_nonneg_left ((coupledTraceNorm_le_sobolevSize prev b).trans hPrevBase) (hBnonneg n))) hM
      _ ≤ (M*P^a₀)*(prev.sobolevSize n+Bn*S b) := by
        rw [mul_assoc M (P^a₀) (prev.sobolevSize n+Bn*S b)]
        apply mul_le_mul_of_nonneg_left _ hM
        rw [mul_add,show Bn*(P^a₀*S b) = P^a₀*(Bn*S b) by ring]
        exact add_le_add (le_mul_of_one_le_left hPrev hScale) le_rfl
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg hPrev (mul_nonneg (hBnonneg n) hSn))
        have hExp : d*(n+1)+a₀ ≤ (d+a₀)*(n+1) := by
          rw [Nat.add_mul]
          apply Nat.add_le_add_left
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left a₀ (show 1 ≤ n+1 by omega)
        calc
          _ = P^(d*(n+1)+a₀)*Real.exp ((d:ℝ)*((n:ℝ)+1)^4) := by dsimp only [M]; rw [pow_add]; ring
          _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hPone hExp)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right d a₀)
              (by positivity))) (Real.exp_nonneg _) (by positivity)

set_option maxHeartbeats 13500000 in
/-- Recover the original symmetric scalar `σ=c²(c⁻²σ)` at the current
order after estimating the kinetic acoustic equation. The output trace
is built by the actual multiplier applied to the given trace of `Y`. -/
theorem AcousticDriveSolution.exists_symmetricTrace_bound_of_kinetic_words
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ {c γ f : SpaceTime → ℝ} {v K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f K),
    let I := Icc (0:ℝ) T
    let m := n+1
    (∀ (s : I) x, c (s,x) ∈ Icc P⁻¹ P) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : I, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    ∀ (B W : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) → W [] = Y.energyTrace →
    ∀ Ctop : ℝ, (∀ i : Fin m → Fin 3, ‖W ((List.ofFn i).map axis)‖ ≤ Ctop) →
    ∃ V : List Space → Trace T EnergySpace,
      (∀ s, HasSpatialWeakDerivativesTo m (fun j => V j s)) ∧
      (∀ s : I, (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c (s,x))^2)⁻¹*(V [] s x).fst,(V [] s x).snd)) ∧
      ‖spatialSobolevTraceSize V m‖ ≤ P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^4)*
        ((2:ℝ)^m*(‖spatialSobolevTraceSize W n‖+Ctop)+
          weightedInverseBackgroundSobolevNorm m B Γ E*‖spatialSobolevTraceSize W b‖) := by
  obtain ⟨d,_,hCompare⟩ := exists_soundSquarePair_finiteSobolev_bounds_of_background basis b a₀ (by omega)
    4 (by decide)
  refine ⟨d,?_⟩
  intro T P hT hP n hbn c γ f v K Y I m hRange hc hv hγ B W Γ E hB hΓ hB₀ hΓ₀ hBLo hW hW₀ Ctop hTop
  let P₀ := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let Id : AcousticFibre →L[ℝ] AcousticFibre := ContinuousLinearMap.id ℝ AcousticFibre
  let A (s : I) (x : Space) := Id+((c (s,x))^(2:ℝ)-1) • P₀
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hp : 0 < P⁻¹ := inv_pos.mpr hPpos
  have hCoeff : HasContinuousBoundedSpatialDerivativesTo m A :=
    soundSquareMultiplier_finite_spatial_coefficients_of_background m hp (Or.inl rfl) c v hc hv
      (fun s x => (hRange s x).1) B (fun s l e hl => hB s l e (by omega)) hB₀ Id P₀
  have hSmooth (s : I) : ContDiff ℝ ∞ (A s) := by
    simp only [A,Real.rpow_two]
    exact contDiff_const.add (((hc s).pow 2 |>.sub contDiff_const).smul contDiff_const)
  obtain ⟨V,hV,hVRep⟩ := exists_trace_spatialJets_of_finiteMultiplier A hSmooth hCoeff W hW
  have hBack (j : ℕ) : 0 ≤ weightedInverseBackgroundSobolevNorm j B Γ E := by
    unfold weightedInverseBackgroundSobolevNorm
    positivity
  have hBLo' : (3:ℝ)^(b+2)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : b+2 ≤ b+3)) (hBack _)).trans hBLo
  let U : List Space → Trace T SpatialL2 := fun _ => 0
  have hCoupled (k : ℕ) : ‖coupledSobolevTraceSize k U W‖ ≤ ‖spatialSobolevTraceSize W k‖ := by
    have hZero : ‖spatialSobolevTraceSize U k‖ ≤ 0 := by
      simpa only [mul_zero] using spatialSobolevTraceSize_le_of_wordBounds k U (le_refl (0:ℝ))
        (fun _ _ _ => by simp [U])
    exact (norm_coupledSobolevTraceSize_le k U W).trans (by simpa only [zero_add] using add_le_add_left hZero _)
  obtain ⟨_,hHigh⟩ := hCompare hT.le hP (Or.inl rfl) (Nat.le_succ_of_le hbn) c γ v hRange
    hv hc hγ B Γ E hB hΓ hB₀ hΓ₀ hBLo' U W V hW hV hVRep
  have hTopPos : 0 ≤ Ctop := (norm_nonneg (W ((List.ofFn (fun _ : Fin m => (0:Fin 3))).map axis))).trans (hTop _)
  have hWords : ‖spatialSobolevTraceSize W m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize W n‖+Ctop) := by
    apply spatialSobolevTraceSize_le_of_wordBounds m W (add_nonneg (norm_nonneg _) hTopPos)
    intro k hk i
    by_cases hkn : k ≤ n
    · exact (norm_coordinate_traceWord_le_sobolevTraceSize W hkn i).trans (le_add_of_nonneg_right hTopPos)
    · have he : k = m := by dsimp only [m] at *; omega
      subst k
      exact (hTop i).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨V,hV,?_,(norms_le_coupledSobolevTraceSize m U V).2.trans (hHigh.trans ?_)⟩
  · intro s
    filter_upwards [hVRep s] with x hx
    have hProd : V [] s x = energyPairMap
        (c (s,x)^2*(W [] s x).fst,(W [] s x).snd) := by
      rw [hx]
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change (W [] s x).fst+((c (s,x))^(2:ℝ)-1)*(W [] s x).fst = c (s,x)^2*(W [] s x).fst
        rw [Real.rpow_two]
        ring
      · change (W [] s x).snd+((c (s,x))^(2:ℝ)-1) • (0:Space) = (W [] s x).snd
        rw [smul_zero,add_zero]
    rw [← hW₀,hProd]
    have hC := (hp.trans_le (hRange s x).1).ne'
    change W [] s x = energyPairMap
      (((c (s,x))^2)⁻¹*(c (s,x)^2*(W [] s x).fst),(W [] s x).snd)
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hC),one_mul]
    rfl
  · exact mul_le_mul_of_nonneg_left (add_le_add ((hCoupled m).trans hWords)
      (mul_le_mul_of_nonneg_left (hCoupled b) (hBack m))) (by positivity)

end ChaplyginBlowup.Acoustic
