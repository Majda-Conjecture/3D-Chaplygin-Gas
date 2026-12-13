import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.FixedContinuousSobolevMultiplier
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.SpatialCoefficientSupBound

/-! At each fixed order the actual acoustic covector product
`(∇v)ᵀ ∇ψ` uses only bounded derivatives of the background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

set_option maxHeartbeats 24500000 in
theorem PhysicalInverseSpatialReadout.exists_fixedMomentumAdjoint_timeJets
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    ∃ U : List Space → TimeL2 T SpatialL2,
      HasTimeL2SpatialWeakDerivativesTo n U ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        U [] t x = (velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖U (w.map axis)‖ ≤ P^d*prev.sobolevSize n := by
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let E := hilbertOperatorEntries basis
  let Adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  let L := E.comp Adj
  obtain ⟨C,hC,hSup⟩ := exists_hilbertOperator_fixedDerivative_cap basis
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C*‖L‖) (by norm_num : (1:ℝ)<2)
  let d := a₀+2*b+(k+a₀)+b
  refine ⟨d,?_⟩
  intro T P hT hP hT₀ n hn c β f X v F G J Y prev I hc hv Bg hBg hBg₀ hBudget
  have hP₀ := zero_lt_two.trans_le hP
  have hP₁ := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  let H (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hH (t : I) : ContDiff ℝ ∞ (H t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  let V := WithLp.sndL 2 ℝ ℝ Space
  have hV : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound zero_le_one
    intro q
    change ‖q.snd‖ ≤ 1*‖q‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) q
  let N := (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let A (t : I) (x : Space) := velocityJacobian v (t,x)
  have hA (t : I) : ContDiff ℝ ∞ (A t) := (hv t).fderiv_right (by simp)
  let K (t : I) (x : Space) := Adj (A t x)
  have hK (t : I) : ContDiff ℝ ∞ (K t) := Adj.contDiff.comp (hA t)
  have hVjets : HasContinuousBoundedSpatialDerivativesTo (n+1) (fun (t : I) x => v (t,x)) :=
    (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := n+1) le_rfl Bg H hH
      (fun t l e hl => hBg t l e (hl.trans_le (by omega))) hBg₀).map V hH
  have hKjets : HasContinuousBoundedSpatialDerivativesTo n K :=
    (hVjets.fderiv hv).map Adj hA
  have hNword (t : I) (w : List (Fin 3)) (hw : w.length ≤ b+2) :
      let g := orderedDerivative (w.map axis) (A t)
      MemLp g 2 (volume : Measure Space) ∧ lpNorm g 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace
      (show w.length+1 ≤ b+4 by omega) V Bg H hH hBg hBg₀ t
    have hWord := lpNorm_velocityJacobian_coordinate_le (v := v) (t := (t:ℝ)) (hv t) w h.1
    refine ⟨hWord.1,hWord.2.trans (h.2.trans ?_)⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (norm_nonneg (spatialSobolevTraceSize Bg (b+4))))
      (by positivity) (by positivity)
  have hMat (t : I) (w : List (Fin 3)) (hw : w.length ≤ b+2) :
      let g := Sobolev.coordinateJet (fun x => E (K t x-0)) w
      MemLp g 2 (volume : Measure Space) ∧ lpNorm g 2 volume ≤ ‖L‖*N := by
    intro g
    let u := orderedDerivative (w.map axis) (A t)
    have he : g = L ∘ u := by
      change orderedDerivative (w.map axis) (fun x => E (K t x-0)) = L ∘ u
      simp only [sub_zero]
      exact funext fun x => orderedDerivative_map isOpen_univ _ L (hA t).contDiffOn (mem_univ x)
    rw [he]
    obtain ⟨hMem,hVal⟩ := hNword t w hw
    refine ⟨L.comp_memLp' hMem,?_⟩
    have h := lpNorm_mono_real (hMem.norm.const_mul ‖L‖) (fun x => L.le_opNorm (u x))
    change lpNorm (L ∘ u) 2 volume ≤ lpNorm (‖L‖ • fun x => ‖u x‖) 2 volume at h
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg L),lpNorm_norm hMem.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hVal (norm_nonneg L))
  have hCap (w : List (Fin 3)) (hw : w.length ≤ n) (t : I) (x : Space) :
      ‖orderedDerivative (w.map axis) (K t) x‖ ≤ P^(k+a₀) := by
    have h := hSup (b := b) (S := 0) (mul_nonneg (norm_nonneg L) hN)
      (K t) (fun _ => 0) (hK t) contDiff_const (hMat t)
      (fun w _ x => by
        cases w with
        | nil => simp
        | cons i l =>
          rw [orderedDerivative_const_nonempty (0:Space →L[ℝ] Space) ((i::l).map axis) (by simp)]
          simp) w (hw.trans hn) x
    rw [zero_add] at h
    calc
      _ ≤ (C*‖L‖)*N := h.trans_eq (by ring)
      _ ≤ P^k*P^a₀ := mul_le_mul (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) hBudget hN (by positivity)
      _ = _ := (pow_add _ _ _).symm
  let Q (l : List Space) := acousticVectorL2.compLeftContinuous ℝ I (prev.acoustic l)
  have hQ (t : I) : HasSpatialWeakDerivativesTo n (fun l => Q l t) := fun l e hl =>
    (prev.acoustic_spatial t l e hl).compLpL V
  obtain ⟨B,hB,hB₀⟩ := exists_trace_spatialJets_of_finiteMultiplier K hK hKjets Q hQ
  have hQnorm : ‖spatialSobolevTraceSize Q n‖ ≤ (2:ℝ)^n*prev.sobolevSize n := by
    have hPrev := prev.traceNorms_le_sobolevSize n
    have hPrev₀ := (norm_nonneg _).trans hPrev.2
    apply spatialSobolevTraceSize_le_of_wordBounds n Q hPrev₀
    intro j hj i
    let l := (List.ofFn i).map axis
    apply (ContinuousMap.norm_le _ hPrev₀).mpr
    intro t
    change ‖acousticVectorL2 (prev.acoustic l t)‖ ≤ _
    have hOp : ‖acousticVectorL2‖ ≤ 1 := V.norm_compLpL_le.trans hV
    exact ((acousticVectorL2.le_of_opNorm_le hOp _).trans_eq (one_mul _)).trans
      (((prev.acoustic l).norm_coe_le_norm t).trans
        ((norm_coordinate_traceWord_le_sobolevTraceSize prev.acoustic hj i).trans hPrev.2))
  let U (l : List Space) := traceToLp hT.le (B l)
  have hU := predecessor_traceToLp_spatialWord_bound hT.le B hB
  refine ⟨U,hU.1,?_,?_⟩
  · filter_upwards [ae_timeInterior T,traceToLp_ae hT.le (B [])] with t ht hProd
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change U [] t = B [] (projIcc 0 T hT.le t) at hProd
    rw [hs] at hProd
    rw [hProd]
    filter_upwards [hB₀ s,acousticVectorL2_ae (prev.acoustic [] s),prev.acoustic_rep s,Y.trace_rep s]
      with x hBx hQx hA₀ hY
    change Q [] s x = (prev.acoustic [] s x).snd at hQx
    have hVector : (prev.acoustic [] s x).snd = Y.state.q (t,x) :=
      congrArg (fun z : AcousticFibre => z.snd) (hA₀.symm.trans hY.symm)
    rw [hBx,hQx,hVector]
    rfl
  · intro w hw
    have hNorm := norm_spatialSobolevTraceSize_le_of_fixedMultiplier K hK hKjets
      (pow_nonneg hP₀.le _) hCap Q B hQ hB hB₀
    have hTwo (j : ℕ) : (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP j
    have h₂ : (2:ℝ)^n ≤ P^b := (hTwo n).trans (pow_le_pow_right₀ hP₁ hn)
    have h₂₂ : (2:ℝ)^(2*n) ≤ P^(2*b) :=
      (hTwo (2*n)).trans (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left 2 hn))
    have hPrev₀ := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
    calc
      _ ≤ Real.sqrt T*‖spatialSobolevTraceSize B n‖ := (hU.2 n le_rfl).2 w hw
      _ ≤ Real.sqrt T*((2:ℝ)^(2*n)*P^(k+a₀)*((2:ℝ)^n*prev.sobolevSize n)) :=
        mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_left hQnorm (by positivity))) (Real.sqrt_nonneg _)
      _ ≤ P^a₀*(P^(2*b)*P^(k+a₀)*(P^b*prev.sobolevSize n)) :=
        mul_le_mul hT₀ (mul_le_mul
          (mul_le_mul_of_nonneg_right h₂₂ (by positivity))
          (mul_le_mul_of_nonneg_right h₂ hPrev₀) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (P^a₀*P^(2*b)*P^(k+a₀)*P^b)*prev.sobolevSize n := by ring
      _ = _ := by rw [← pow_add,← pow_add,← pow_add]

end ChaplyginBlowup.Acoustic
