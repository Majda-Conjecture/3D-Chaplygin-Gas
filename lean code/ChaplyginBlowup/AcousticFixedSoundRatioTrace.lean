import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticSoundPowerTraceBudget
import ChaplyginBlowup.FixedContinuousSobolevMultiplier
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The actual inputs `σ/c`, `cσ`, and `∇ψ` to the Jacobi sources at the
fixed base orders, with their strong traces and zero left endpoints. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev HasContinuousBoundedSpatialDerivativesTo

set_option maxHeartbeats 18000000 in
theorem PhysicalInverseSpatialReadout.exists_fixedSoundPowerTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, n ≤ b →
    ∀ {c β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∃ U : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
      U [] (leftEndpoint hT.le) = 0 ∧
      (∀ t : I, ∀ᵐ x ∂(volume : Measure Space), U [] t x =
        energyPairMap ((if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)),Y.state.q (t,x))) ∧
      ‖spatialSobolevTraceSize U n‖ ≤ P^d*prev.sobolevSize n := by
  let L := WithLp.fstL 2 ℝ ℝ Space
  let P₀ := (energyPairMap.comp (inl ℝ ℝ Space)).comp L
  let One := ContinuousLinearMap.id ℝ AcousticFibre
  let E := Real.exp (8*((b:ℝ)+3)^3)
  obtain ⟨C,hC,hSup⟩ := exists_soundPower_fixedDerivative_cap A One P₀
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖One‖+C*E) (by norm_num : (1:ℝ)<2)
  let d₀ := 4*(b+3)+(a₀+1)+k
  refine ⟨2*b+d₀,?_⟩
  intro T P hT hP n hn c β f X v F G J Y prev I hc hv hRange Bg hBg hBg₀ hBudget
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hp (t : I) (x : Space) : 0 < c (t,x) := (inv_pos.mpr hP₀).trans_le (hRange t x).1
  let H (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hH (t : I) : ContDiff ℝ ∞ (H t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  let N := 1+(3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖
  have hN₁ : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hN : N ≤ P^(a₀+1) := by
    rw [pow_succ]
    calc
      N ≤ P^a₀+P^a₀ := add_le_add (one_le_pow₀ hP₁) hBudget
      _ = P^a₀*2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    change ‖z.fst‖ ≤ 1*‖z‖
    simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) z
  have hRead (t : I) (j : ℕ) (hj : j ≤ b+2) :
      let w := iteratedFDeriv ℝ j (fun x => c (t,x)-1)
      MemLp w 2 (volume : Measure Space) ∧ lpNorm w 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (show j ≤ b+4 by omega) L Bg H hH hBg hBg₀ t
    refine ⟨h.1,h.2.trans ?_⟩
    exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) (show j ≤ b+3 by omega))
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg (spatialSobolevTraceSize Bg (b+4)))).trans_eq (one_mul _))
      (by positivity) (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  let IScale := P^(4*(b+3))*N
  have hS : 1 ≤ IScale := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) hN₁
  have hScale : IScale ≤ P^(4*(b+3)+(a₀+1)) :=
    (mul_le_mul_of_nonneg_left hN (by positivity)).trans_eq (pow_add _ _ _).symm
  let Q (t : I) (x : Space) := One+((c (t,x))^s-1) • P₀
  have hAbs : |s| ≤ 3 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hCap (l : List (Fin 3)) (hl : l.length ≤ n) (t : I) (x : Space) :
      ‖orderedDerivative (l.map axis) (Q t) x‖ ≤ P^d₀ := by
    calc
      _ ≤ ‖One‖+C*(P^(4*(b+3))*E*N) := hSup hP hAbs b
        (fun x => c (t,x)) (hc t) (hRange t) hN₀ (hRead t) l (hl.trans hn) x
      _ = ‖One‖+IScale*(C*E) := by dsimp only [IScale]; ring
      _ ≤ IScale*‖One‖+IScale*(C*E) :=
        add_le_add (le_mul_of_one_le_left (norm_nonneg _) hS) le_rfl
      _ = IScale*(‖One‖+C*E) := (mul_add _ _ _).symm
      _ ≤ P^(4*(b+3)+(a₀+1))*P^k := mul_le_mul hScale
        (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  let c₀ (t : I) (x : Space) := c (t,x)
  have hC₀ : HasContinuousBoundedSpatialDerivativesTo n c₀ := by
    have hs := (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := n) le_rfl Bg H hH
      (fun t l e hl => hBg t l e (hl.trans_le (by omega))) hBg₀).map L hH
    change HasContinuousBoundedSpatialDerivativesTo n (fun t x => c₀ t x-1) at hs
    simpa only [sub_add_cancel] using hs.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  have hSound : HasContinuousBoundedSpatialDerivativesTo n (fun t x => (c₀ t x)^s) := by
    rcases hs with h | h
    · simpa only [h,Real.rpow_neg_one] using hC₀.inv (inv_pos.mpr hP₀) hc (fun t x => (hRange t x).1)
    · simpa only [h,Real.rpow_one] using hC₀
  have hPower (t : I) : ContDiff ℝ ∞ (fun x => (c₀ t x)^s) := (hc t).rpow_const_of_ne (fun x => (hp t x).ne')
  let Act := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
  have hQ (t : I) : ContDiff ℝ ∞ (Q t) :=
    contDiff_const.add (((hPower t).sub contDiff_const).smul contDiff_const)
  have hJets : HasContinuousBoundedSpatialDerivativesTo n Q := by
    have hShift := (hSound.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ)) hPower
      (fun _ => contDiff_const)).map Act (fun t => (hPower t).sub contDiff_const)
    simpa only [Q,Act,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply] using
      (HasContinuousBoundedSpatialDerivativesTo.const One).add hShift (fun _ => contDiff_const)
        (fun t => Act.contDiff.comp ((hPower t).sub contDiff_const))
  obtain ⟨U,hU,hProd⟩ := exists_trace_spatialJets_of_finiteMultiplier Q hQ hJets
    prev.acoustic prev.acoustic_spatial
  have hU₀ (t : I) : ∀ᵐ x ∂(volume : Measure Space), U [] t x =
      energyPairMap ((if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)),Y.state.q (t,x)) := by
    filter_upwards [hProd t,prev.acoustic_rep t,Y.trace_rep t] with x hx hw hy
    have he := hy.trans hw
    have hPval : Y.state.p (t,x) = ((c (t,x))^2)⁻¹*(prev.acoustic [] t x).fst :=
      congrArg (fun z : AcousticFibre => z.fst) he
    have hQval : Y.state.q (t,x) = (prev.acoustic [] t x).snd :=
      congrArg (fun z : AcousticFibre => z.snd) he
    rw [hx,hQval]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (prev.acoustic [] t x).fst+((c (t,x))^s-1)*(prev.acoustic [] t x).fst =
        if s = -1 then c (t,x)*Y.state.p (t,x) else c (t,x)^3*Y.state.p (t,x)
      rw [hPval]
      rcases hs with h | h
      · rw [h,Real.rpow_neg_one,if_pos rfl]
        field_simp [(hp t x).ne']
        ring
      · rw [h,Real.rpow_one,if_neg (by norm_num : (1:ℝ) ≠ -1)]
        field_simp [(hp t x).ne']
        ring
    · change (prev.acoustic [] t x).snd+((c (t,x))^s-1) • (0:Space) = _
      rw [smul_zero,add_zero]
      rfl
  refine ⟨U,hU,?_,hU₀,?_⟩
  · let t := leftEndpoint hT.le
    apply Lp.ext
    have hY := Y.trace_rep t
    rw [Y.zero_trace] at hY
    filter_upwards [hU₀ t,hY,Lp.coeFn_zero AcousticFibre 2 (volume : Measure Space)] with x hu hy hz
    have h0 := hy.trans hz
    have hp₀ : Y.state.p (t,x) = 0 := congrArg (fun z : AcousticFibre => z.fst) h0
    have hq₀ : Y.state.q (t,x) = 0 := congrArg (fun z : AcousticFibre => z.snd) h0
    rw [hu,hz,hp₀,hq₀]
    simp only [mul_zero,ite_self]
    exact map_zero energyPairMap
  · have hNorm := norm_spatialSobolevTraceSize_le_of_fixedMultiplier Q hQ hJets
      (pow_nonneg hP₀.le _) hCap prev.acoustic U prev.acoustic_spatial hU hProd
    calc
      _ ≤ (2:ℝ)^(2*n)*P^d₀*‖spatialSobolevTraceSize prev.acoustic n‖ := hNorm
      _ ≤ P^(2*b)*P^d₀*prev.sobolevSize n := mul_le_mul
        (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ zero_le_two hP (2*n)).trans
          (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left 2 hn))) (by positivity))
        (prev.traceNorms_le_sobolevSize n).2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]

/-- The ratio `σ/c` in the original Jacobi value source. -/
theorem PhysicalInverseSpatialReadout.exists_fixedSoundRatioTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → ∀ {n : ℕ}, n ≤ b →
    ∀ {c β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∃ U : List Space → Trace T EnergySpace,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) ∧
      U [] (leftEndpoint hT.le) = 0 ∧
      (∀ t : I, ∀ᵐ x ∂(volume : Measure Space), U [] t x =
        energyPairMap (c (t,x)*Y.state.p (t,x),Y.state.q (t,x))) ∧
      ‖spatialSobolevTraceSize U n‖ ≤ P^d*prev.sobolevSize n := by
  simpa only [if_pos rfl,ite_true] using (exists_fixedSoundPowerTrace A b a₀ (-1) (Or.inl rfl))

end ChaplyginBlowup.Acoustic
