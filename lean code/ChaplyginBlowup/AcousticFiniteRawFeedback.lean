import ChaplyginBlowup.AcousticFiniteJacobianProduct
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFiniteRegularisedEnergy
import ChaplyginBlowup.AcousticFiniteWeightFeedback
import ChaplyginBlowup.AcousticPhysicalFeedbackDecomposition
import ChaplyginBlowup.AcousticTimeSubinterval
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.TimeL2FromBoundedSpatialSlices

/-! The actual symmetric acoustic feedback before the vector component
is sent through the mass gradient projection. -/

noncomputable section

open Set Finset Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The raw pressure component and the scalar weight source in the symmetric variables. -/
def rawSymmetricAcousticFeedback (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  acousticWeightFeedback a R c v z+pressureSkewMap (velocitySkew v z)

set_option maxHeartbeats 6000000 in
theorem rawSymmetricAcousticFeedback_apply (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (hC : c z ≠ 0) (Y : AcousticFibre) :
    let L := conjugatingLogGradient a R z.2
    rawSymmetricAcousticFeedback a R c v z Y =
      energyPairMap (⟪v z,L⟫*Y.fst-c z*⟪L,Y.snd⟫,
        weightedPressureOperator a R c v z ((c z)⁻¹^2*Y.fst,Y.snd)) := by
  intro L
  change acousticWeightFeedback a R c v z Y+-energyPairMap (0,velocitySkew v z Y.snd) = _
  rw [acousticWeightFeedback_apply,← map_neg,← map_add,weightedPressureOperator_apply]
  have hcub : (c z)^3*((c z)⁻¹^2*Y.fst)=c z*Y.fst := by field_simp
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [Prod.mk_add_mk,Prod.neg_mk,neg_zero,add_zero]
    rfl
  · simp only [Prod.mk_add_mk,Prod.neg_mk,conjugatingPressureSource,hcub]
    abel

set_option maxHeartbeats 25000000 in
/-- Construct the actual raw feedback and its finite weak derivatives on
each subinterval. The spatial multiplier budget is fixed on the original
slab; converting to time L² introduces the factor `sqrt d`. -/
theorem exists_acousticFinite_rawFeedback_onSubintervals
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 5 ≤ m)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℝ) (_hb : 0 ≤ b) (hd : 0 < d) (_hbd : b+d ≤ T),
      ∀ (Y : List Space → Trace d EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
      ∃ F : List Space → TimeL2 d EnergySpace,
        HasTimeL2SpatialWeakDerivativesTo m F ∧
        (∀ᵐ s ∂timeMeasure d, ∀ᵐ x ∂(volume : Measure Space),
          F [] s x = rawSymmetricAcousticFeedback a R c v (b+s,x) (traceToLp hd.le (Y []) s x)) ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  classical
  let I := Icc (0:ℝ) T
  let W := AcousticCoordinateWord m
  let K (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
  obtain ⟨hK,hKj⟩ := acousticWeightFeedback_continuousBoundedSpatialDerivatives (a := a) hR m hc hv G hG hG₀
  obtain ⟨P,hRep,hProd⟩ := exists_finite_spatialMultiplierTrace K hK hKj
  let B := ∑ α : W, ‖P α.directions‖
  have hB : 0 ≤ B :=
    Finset.sum_nonneg (f := fun β : W => ‖P β.directions‖) fun β _ => norm_nonneg (P β.directions)
  have hP (w : List (Fin 3)) (hw : w.length ≤ m) (t : I) : ‖P (w.map axis) t‖ ≤ B := by
    let α : W := AcousticCoordinateWord.ofList w hw
    rw [← AcousticCoordinateWord.directions_ofList w hw]
    exact ((P α.directions).norm_coe_le_norm t).trans
      (Finset.single_le_sum (f := fun β : W => ‖P β.directions‖)
        (fun β _ => norm_nonneg (P β.directions)) (mem_univ α))
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let A := pressureSkewMap.comp (ContinuousLinearMap.id ℝ _-adj.toContinuousLinearEquiv.toContinuousLinearMap)
  let J (t : I) (x : Space) := A (fderiv ℝ (fun y => v (t,y)) x)
  have hJdef (t : I) (x : Space) : J t x = pressureSkewMap (velocitySkew v (t,x)) := rfl
  obtain ⟨L,hL,hJacobi⟩ := exists_acousticJacobianAction_slice_words basis A
  let g (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let proj := WithLp.sndL 2 ℝ ℝ Space
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hSmall (t : I) : HasSpatialWeakDerivativesTo (m+1) (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (Nat.le_succ _))
  let N := 1+(3:ℝ)^(m+1)*(‖proj‖*‖spatialSobolevTraceSize G (m+1)‖)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hVel (t : I) (j : ℕ) (hj : j ≤ m+1) :
      MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hj proj G g hg hSmall hG₀ t
    have hBound : (3:ℝ)^j*(‖proj‖*‖spatialSobolevTraceSize G (m+1)‖) ≤ N := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact ⟨h.1,h.2.trans hBound⟩
  have hG₃ (t : I) : HasSpatialWeakDerivativesTo (1+2) (fun l => G l t) :=
    fun l e hl => hG t l e (hl.trans_le (by omega))
  have hgJ : HasContinuousBoundedSpatialDerivativesTo 1 g :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace le_rfl G g hg hG₃ hG₀
  have hVJ : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => v (t,x)) := hgJ.map proj hg
  have hDiff (t : I) : ContDiff ℝ ∞ (fderiv ℝ (fun x => v (t,x))) := (hv t).fderiv_right (by simp)
  have hJj : HasContinuousBoundedSpatialDerivativesTo 0 J := (hVJ.fderiv hv).map A hDiff
  obtain ⟨Jop,hJop,_⟩ := exists_finite_spatialMultiplierTrace J
    (fun t => A.contDiff.comp (hDiff t)) hJj
  let C := (2:ℝ)^m*(B+L*N)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro b d hb hd hbd Y hY M hM hWord
  let I' := Icc (0:ℝ) d
  let e := slabTimeEmbedding hb hbd
  let P' (l : List Space) := (P l).comp e
  obtain ⟨V,hV,hBase,hVeq⟩ := exists_trace_spatialJets_of_multiplierTrace
    (fun (t : I') => K (e t)) P'
    (fun l hl t u => hRep l hl (e t) u) (fun l k hl t _ _ h => hProd l k hl (e t) h) Y hY
  have hW (t : I') (w : List (Fin 3)) (hw : w.length ≤ m) :
      ‖V (w.map axis) t‖ ≤ (2:ℝ)^m*(B*M) := by
    rw [hVeq]
    have h := norm_orderedJetProduct_le_of_operatorBound (fun l => P' (l.map axis) t)
      (fun l => Y (l.map axis) t) w hB (fun l hl => hP l (hl.trans hw) (e t))
      (fun l hl => ((Y (l.map axis)).norm_coe_le_norm t).trans (hWord l (hl.trans hw)))
    have h' : ‖orderedJetProduct (fun l => P' l t) (fun l => Y l t) (w.map axis)‖ ≤
        (2:ℝ)^w.length*(B*M) := by
      simpa only [orderedJetProduct,derivativePartitions_map,List.map_map,Function.comp_def] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hB hM))
  have hMax (t : I') (j : ℕ) (hj : j ≤ m) : spatialWordMaximum (fun l => Y l t) j ≤ M := by
    apply Finset.sup'_le
    intro i _
    exact ((Y ((List.ofFn i).map axis)).norm_coe_le_norm t).trans
      (hWord (List.ofFn i) (by simpa only [List.length_ofFn] using hj))
  choose Z hZ hZ₀ hZb using fun t : I' =>
    hJacobi hm (fun x => v (e t,x)) (hv (e t)) (fun l => Y l t) (hY t)
      hN hM (hVel (e t)) (fun j hj => hMax t j hj)
  have hZeq (t : I') : Z t [] = Jop [] (e t) (Y [] t) :=
    Lp.ext ((hZ₀ t).trans ((hJop [] (Nat.zero_le 0) (e t) (Y [] t)).symm))
  have hZc : Continuous (fun t : I' => Z t []) :=
    (((Jop []).continuous.comp e.continuous).clm_apply (Y []).continuous).congr (fun t => (hZeq t).symm)
  let F' (t : I') (l : List Space) := V l t+Z t l
  have hF' (t : I') : HasSpatialWeakDerivativesTo m (F' t) := fun l k hl =>
    (hV t l k hl).add (hZ t l k hl)
  have hF'b (t : I') (w : List (Fin 3)) (hw : w.length ≤ m) : ‖F' t (w.map axis)‖ ≤ C*M := by
    exact ((norm_add_le _ _).trans (add_le_add (hW t w hw) (hZb t w hw))).trans_eq
      (by dsimp only [C]; ring)
  obtain ⟨F,hF,hF₀,hFb⟩ := exists_timeL2_spatialJets_of_boundedSlices hd.le (mul_nonneg hC hM) m F'
    ((V []).continuous.add hZc) hF' hF'b
  refine ⟨F,hF,?_,fun w hw => (hFb w hw).trans_eq (by ring)⟩
  filter_upwards [hF₀,traceToLp_ae hd.le (Y []),
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := d))]
    with s hs hy hsI
  let t : I' := ⟨s,Ioc_subset_Icc_self hsI⟩
  have ht : projIcc 0 d hd.le s = t := projIcc_of_mem hd.le t.property
  rw [ht] at hs
  change traceToLp hd.le (Y []) s = Y [] (projIcc 0 d hd.le s) at hy
  rw [ht] at hy
  rw [show F [] s = V [] t+Z t [] from hs,hy]
  filter_upwards [Lp.coeFn_add (V [] t) (Z t []),hBase t,hZ₀ t] with x hAdd hW₀ hJ₀
  rw [show (V [] t+Z t []) x = V [] t x+Z t [] x from hAdd,hW₀,hJ₀]
  exact rfl

set_option maxHeartbeats 16000000 in
/-- Form the actual raw feedback in fixed-order multiplication spaces
with a common bound on all translated subintervals. -/
theorem exists_acousticFinite_fixedRawFeedback_onSubintervals
    {T a R : ℝ} (hR : 0 < R) (m : ℕ)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x : Space => v (t,x)))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℝ) (_hb : 0 ≤ b) (hd : 0 < d) (_hbd : b+d ≤ T),
      ∀ (Y : List Space → Trace d EnergySpace),
        (∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t)) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ w : List (Fin 3), w.length ≤ m → ‖Y (w.map axis)‖ ≤ M) →
      ∃ F : List Space → TimeL2 d EnergySpace,
        HasTimeL2SpatialWeakDerivativesTo m F ∧
        (∀ᵐ s ∂timeMeasure d, ∀ᵐ x ∂(volume : Measure Space),
          F [] s x = rawSymmetricAcousticFeedback a R c v (b+s,x) (traceToLp hd.le (Y []) s x)) ∧
        ∀ w : List (Fin 3), w.length ≤ m → ‖F (w.map axis)‖ ≤ Real.sqrt d*C*M := by
  classical
  let I := Icc (0:ℝ) T
  let W := AcousticCoordinateWord m
  let K (t : I) (x : Space) := acousticWeightFeedback a R c v (t,x)
  let Q (t : I) (x : Space) := rawSymmetricAcousticFeedback a R c v (t,x)
  let g (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let A := pressureSkewMap.comp (ContinuousLinearMap.id ℝ _-adj.toContinuousLinearEquiv.toContinuousLinearMap)
  let J (t : I) (x : Space) := A (fderiv ℝ (fun y => v (t,y)) x)
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hgJ : HasContinuousBoundedSpatialDerivativesTo (m+1) g :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G g hg hG hG₀
  have hvJ : HasContinuousBoundedSpatialDerivativesTo (m+1) (fun (t : I) x => v (t,x)) :=
    hgJ.map (WithLp.sndL 2 ℝ ℝ Space) hg
  have hVd (t : I) : ContDiff ℝ ∞ (fderiv ℝ (fun x => v (t,x))) := (hv t).fderiv_right (by simp)
  have hJ (t : I) : ContDiff ℝ ∞ (J t) := A.contDiff.comp (hVd t)
  have hJj : HasContinuousBoundedSpatialDerivativesTo m J := (hvJ.fderiv hv).map A hVd
  obtain ⟨hK,hKj⟩ := acousticWeightFeedback_continuousBoundedSpatialDerivatives (a := a) hR m hc hv G
    (fun t l e hl => hG t l e (hl.trans_le (Nat.le_succ _))) hG₀
  have hQ (t : I) : ContDiff ℝ ∞ (Q t) := (hK t).add (hJ t)
  have hQj : HasContinuousBoundedSpatialDerivativesTo m Q := hKj.add hJj hK hJ
  obtain ⟨P,hRep,hProd⟩ := exists_finite_spatialMultiplierTrace Q hQ hQj
  let B := ∑ α : W, ‖P α.directions‖
  have hB : 0 ≤ B :=
    Finset.sum_nonneg (f := fun β : W => ‖P β.directions‖) fun β _ => norm_nonneg (P β.directions)
  have hP (w : List (Fin 3)) (hw : w.length ≤ m) (t : I) : ‖P (w.map axis) t‖ ≤ B := by
    let α : W := AcousticCoordinateWord.ofList w hw
    rw [← AcousticCoordinateWord.directions_ofList w hw]
    exact ((P α.directions).norm_coe_le_norm t).trans
      (Finset.single_le_sum (f := fun β : W => ‖P β.directions‖)
        (fun β _ => norm_nonneg (P β.directions)) (mem_univ α))
  let C := (2:ℝ)^m*B
  have hC : 0 ≤ C := mul_nonneg (by positivity) hB
  refine ⟨C,hC,?_⟩
  intro b d hb hd hbd Y hY M hM hWord
  let I' := Icc (0:ℝ) d
  let e := slabTimeEmbedding hb hbd
  let P' (l : List Space) := (P l).comp e
  obtain ⟨V,hV,hBase,hVeq⟩ := exists_trace_spatialJets_of_multiplierTrace
    (fun (t : I') => Q (e t)) P'
    (fun l hl t u => hRep l hl (e t) u) (fun l k hl t _ _ h => hProd l k hl (e t) h) Y hY
  have hW (t : I') (w : List (Fin 3)) (hw : w.length ≤ m) : ‖V (w.map axis) t‖ ≤ C*M := by
    rw [hVeq]
    have h := norm_orderedJetProduct_le_of_operatorBound (fun l => P' (l.map axis) t)
      (fun l => Y (l.map axis) t) w hB (fun l hl => hP l (hl.trans hw) (e t))
      (fun l hl => ((Y (l.map axis)).norm_coe_le_norm t).trans (hWord l (hl.trans hw)))
    have h' : ‖orderedJetProduct (fun l => P' l t) (fun l => Y l t) (w.map axis)‖ ≤
        (2:ℝ)^w.length*(B*M) := by
      simpa only [orderedJetProduct,derivativePartitions_map,List.map_map,Function.comp_def] using h
    rw [show C*M = (2:ℝ)^m*(B*M) by simp only [C,mul_assoc]]
    exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hB hM))
  obtain ⟨F,hF,hF₀,hFb⟩ := exists_timeL2_spatialJets_of_boundedSlices hd.le (mul_nonneg hC hM) m
    (fun (t : I') l => V l t) (V []).continuous hV hW
  refine ⟨F,hF,?_,fun w hw => (hFb w hw).trans_eq (by ring)⟩
  filter_upwards [hF₀,traceToLp_ae hd.le (Y []),
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := d))]
    with s hs hy hsI
  let t : I' := ⟨s,Ioc_subset_Icc_self hsI⟩
  have ht : projIcc 0 d hd.le s = t := projIcc_of_mem hd.le t.property
  change traceToLp hd.le (Y []) s = Y [] (projIcc 0 d hd.le s) at hy
  rw [ht] at hs hy
  rw [show F [] s = V [] t from hs,hy]
  exact hBase t

end ChaplyginBlowup.Acoustic
