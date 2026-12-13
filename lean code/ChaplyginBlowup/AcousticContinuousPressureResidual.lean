import ChaplyginBlowup.AcousticPressureResidual
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! The differentiated pressure source and its ordinary remainder
under continuity in time of only the spatial coefficient multipliers
used at the selected order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 18500000 in
theorem AcousticPressureSpatialData.raw_leibniz_in_continuousKineticVariables {T κ a R : ℝ}
    (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H B F)
    {c γ : SpaceTime → ℝ} {v u f : SpaceTime → Space}
    (X U : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = weightedPressureBase a R v u f γ (t,x)) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let Z (l : List Space) := (slabSpatialSlices T).symm (Y.raw l)
    let P := weightedPressureBase a R v u f γ
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x =
      P (t,x)+weightedPressureOperator a R c v (t,x) ((U [] t x).fst,(U [] t x).snd)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hQ t) b (hb t) l)) →
    ∀ l : List Space, l.length ≤ n →
      ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        Z l t = acousticVectorL2 (X l t)+acousticVectorL2 (A [] (U l t))+
          acousticVectorL2 (spatialWeakCommutator A (fun j => U j t) l) := by
  intro τ I Z P Q hRaw hQ b hb hCont
  obtain ⟨D,hD,hSlices,hBase⟩ := exists_timeL2_spatialJets_of_continuousMultiplier hT.le n Q hQ b hb hCont U hU
  let K (l : List Space) := acousticVectorL2.compLpL 2 τ ((X+D) l)
  have hK : HasTimeL2SpatialWeakDerivativesTo n K :=
    (hX.add hD).map acousticVectorL2 (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  have hZ : HasTimeL2SpatialWeakDerivativesTo n Z := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [Z,LinearIsometryEquiv.apply_symm_apply] using Y.raw_spatial l e hl
  have hK₀ : Z [] = K [] := by
    have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    apply Lp.ext
    filter_upwards [hRaw,hBase,hX₀,acousticVectorL2.coeFn_compLpL ((X+D) []),
      Lp.coeFn_add (X []) (D []),hTime] with t hz hd hx hkt hs ht
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hst : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change K [] t = acousticVectorL2 ((X+D) [] t) at hkt
    rw [hkt]
    change (X []+D []) t = X [] t+D [] t at hs
    change Z [] t = acousticVectorL2 ((X []+D []) t)
    rw [hs,map_add]
    apply Lp.ext
    filter_upwards [hz,hx,hd,acousticVectorL2_ae (X [] t),acousticVectorL2_ae (D [] t),
      Lp.coeFn_add (acousticVectorL2 (X [] t)) (acousticVectorL2 (D [] t))] with x hz' hx' hd' hX' hD' hSum
    rw [hSum,Pi.add_apply,hX',hD']
    change Z [] t x = (X [] t x).snd+(D [] t x).snd
    change D [] t x = Q (projIcc 0 T hT.le t) x (U [] t x) at hd'
    rw [hz',hx',hd',hst,weightedKineticPressureFeedback_snd] <;> rfl
  intro l hl
  rw [hZ.eq_of_base hK hK₀ l hl hl]
  filter_upwards [hSlices l hl,acousticVectorL2.coeFn_compLpL ((X+D) l),Lp.coeFn_add (X l) (D l)]
    with t hDt ht hs
  change K l t = acousticVectorL2 ((X+D) l t) at ht
  change (X l+D l) t = X l t+D l t at hs
  let A := spatialOrderedMultiplier (hQ (projIcc 0 T hT.le t)) b (hb (projIcc 0 T hT.le t))
  change D l t = spatialWeakOrderedProduct A (fun j => U j t) l at hDt
  change K l t = _
  rw [ht,show (X+D) l t = X l t+D l t from hs,map_add,hDt,spatialWeakOrderedProduct_eq,map_add]
  abel

set_option maxHeartbeats 22000000 in
theorem AcousticPressureSpatialData.exists_ordinaryPressureResidual_of_continuousMultiplier {T κ a R : ℝ}
    (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H B F)
    (hPos : ∀ᵐ z ∂labelSlabMeasure T, ρ z.1 z.2 ≠ 0)
    {c γ : SpaceTime → ℝ} {v u f : SpaceTime → Space}
    (X W : List Space → TimeL2 T EnergySpace) (U : List Space → Variables ℝ)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hW : HasTimeL2SpatialWeakDerivativesTo n W)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = weightedPressureBase a R v u f γ (t,x))
    (l : List Space) (hl : l.length ≤ n)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      W l t x = (U l).kineticPair (t,x)) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let I' := Ioo (0:ℝ) T
    let L := (slabSpatialSlices T).symm
    let Q (t : I) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    let K := extendTime I' (fun z => -(velocitySkew v z) ((U l).q z))
    let Jw (z : SpaceTime) := conjugatingPressureSource (c z) ((U l).p z) (v z) ((U l).q z)
      (conjugatingLogGradient a R z.2)
    let D := spatialWeakCommutator (fun j => spaceFirstSlabMultiplier (H j))
      (fun j => Y.raw j-Y.gradient j) l
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), L (Y.raw []) t x =
      weightedPressureBase a R v u f γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((W [] t x).fst,(W [] t x).snd)) →
    MemLp K 2 (τ.prod volume) → MemLp Jw 2 (τ.prod volume) →
    ∀ (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T))
      (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (b : List Space → ℝ)
      (hb : ∀ t j x, ‖orderedDerivative j (Q t) x‖ ≤ b j),
    (∀ j : List Space, j.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hQ t) b (hb t) j)) →
    ∃ (J H' : SpaceTime → Space), IsMassSource τ ρ J (Y.potential l) ∧
      MemLp H' 2 (τ.prod volume) ∧ J = K+Jw+H' ∧
      (∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        let C := acousticVectorL2 (spatialWeakCommutator A (fun j => W j t) l)
        ∀ᵐ x ∂(volume : Measure Space), H' (t,x) =
          (X l t x).snd+C x+(ρ t x)⁻¹ • L D t x) ∧
      ∀ C : ℝ, 0 ≤ C →
      (∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        ‖acousticVectorL2 (spatialWeakCommutator A (fun j => W j t) l)‖ ≤ C) →
      ordinaryNorm τ H' ≤ ENNReal.ofReal
        (Real.sqrt T*(‖acousticVectorL2.compLpL 2 τ (X l)‖+‖spaceFirstSlabMultiplier hInv D‖)+T*C) := by
  intro τ I I' L Q K Jw D hRaw hK hJw hInv hQ b hb hCont
  let Jf := (spaceFirstSlabEquiv T).symm (Y.raw l+spaceFirstSlabMultiplier hInv D)
  let J : SpaceTime → Space := Jf
  let H' := J-K-Jw
  have hOrd := Y.orderedMassSource hPos l hl hInv
  change IsMassSource τ ρ J (Y.potential l) ∧
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J (t,x) = L (Y.raw l) t x+(ρ t x)⁻¹ • L D t x at hOrd
  have hJ : MemLp J 2 (τ.prod volume) := Lp.memLp Jf
  have hH' : MemLp H' 2 (τ.prod volume) := (hJ.sub hK).sub hJw
  have hL := Y.raw_leibniz_in_continuousKineticVariables (a := a) (R := R) hT X W hX hW hX₀
    (c := c) hRaw hQ b hb hCont l hl
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hDecomp : ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
      let A := spatialOrderedMultiplier (hQ s) b (hb s)
      let C := acousticVectorL2 (spatialWeakCommutator A (fun j => W j t) l)
      ∀ᵐ x ∂(volume : Measure Space), H' (t,x) =
        (X l t x).snd+C x+(ρ t x)⁻¹ • L D t x := by
    filter_upwards [hOrd.2,hL,hU,hTime] with t hJt ht hUt hIn
    let s := projIcc 0 T hT.le t
    let A := spatialOrderedMultiplier (hQ s) b (hb s)
    let C := acousticVectorL2 (spatialWeakCommutator A (fun j => W j t) l)
    have hs : (s:ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self hIn))
    have hMem : MemLp (Q s) ∞ (volume : Measure Space) :=
      memLp_top_of_bound (hQ s).continuous.aestronglyMeasurable (b [])
        (Eventually.of_forall fun x => hb s [] x)
    have hA : A [] = spatialCoefficientL2 hMem := spatialOrderedMultiplier_nil (hQ s) b (hb s) hMem
    change L (Y.raw l) t = acousticVectorL2 (X l t)+acousticVectorL2 (A [] (W l t))+C at ht
    rw [ht] at hJt
    filter_upwards [hJt,hUt,acousticVectorL2_ae (X l t),acousticVectorL2_ae (A [] (W l t)),
      Lp.coeFn_add (acousticVectorL2 (X l t)+acousticVectorL2 (A [] (W l t))) C,
      Lp.coeFn_add (acousticVectorL2 (X l t)) (acousticVectorL2 (A [] (W l t))),
      spatialCoefficientL2_ae hMem (W l t)]
      with x hj hu hx₁ hx₂ hs₁ hs₂ hact
    have hk : K (t,x) = -(velocitySkew v (t,x)) ((U l).q (t,x)) := by
      change extendTime I' (fun z => -(velocitySkew v z) ((U l).q z)) (t,x) = _
      rw [extendTime,indicator_of_mem (show (t,x) ∈ Prod.fst ⁻¹' I' from hIn)]
    have hp : (A [] (W l t) x).snd = K (t,x)+Jw (t,x) := by
      rw [hA,hact,hu,weightedKineticPressureFeedback_snd]
      change weightedPressureOperator a R c v ((s:ℝ),x) ((U l).p (t,x),(U l).q (t,x)) = _
      rw [hs,weightedPressureOperator_apply,hk] <;> rfl
    change J (t,x)-K (t,x)-Jw (t,x) = (X l t x).snd+C x+(ρ t x)⁻¹ • L D t x
    have h₁ : (acousticVectorL2 (X l t)+acousticVectorL2 (A [] (W l t))+C) x =
        (acousticVectorL2 (X l t)+acousticVectorL2 (A [] (W l t))) x+C x := hs₁
    have h₂ : (acousticVectorL2 (X l t)+acousticVectorL2 (A [] (W l t))) x =
        acousticVectorL2 (X l t) x+acousticVectorL2 (A [] (W l t)) x := hs₂
    have hXx : acousticVectorL2 (X l t) x = (X l t x).snd := hx₁
    have hAx : acousticVectorL2 (A [] (W l t)) x = (A [] (W l t) x).snd := hx₂
    rw [hj,h₁,h₂,hXx,hAx,hp]
    abel
  refine ⟨J,H',hOrd.1,hH',?_,hDecomp,?_⟩
  · funext z
    change J z = K z+Jw z+(J z-K z-Jw z)
    abel
  · intro C hC hCb
    let U := acousticVectorL2.compLpL 2 τ (X l)
    let Z := L (spaceFirstSlabMultiplier hInv D)
    have hZ := spaceFirstSlabMultiplier_slices_ae hInv D
    have hcost := ordinaryNorm_le_of_slice_norms hT.le hC H' U Z
    rw [show ‖Z‖ = ‖spaceFirstSlabMultiplier hInv D‖ from L.norm_map _] at hcost
    apply hcost
    filter_upwards [hDecomp,hCb,hZ,acousticVectorL2.coeFn_compLpL (X l)] with t hDe hB hZt hUt
    let s := projIcc 0 T hT.le t
    let A := spatialOrderedMultiplier (hQ s) b (hb s)
    let C' := acousticVectorL2 (spatialWeakCommutator A (fun j => W j t) l)
    change ‖C'‖ ≤ C at hB
    change U t = acousticVectorL2 (X l t) at hUt
    have hVec : ∀ᵐ x ∂(volume : Measure Space), U t x = (X l t x).snd := by
      rw [hUt]
      exact acousticVectorL2_ae (X l t)
    have hSlice : (fun x => H' (t,x)) =ᵐ[volume] (U t+C'+Z t : TimeSobolev.SpatialL2) := by
      filter_upwards [hDe,hVec,hZt,Lp.coeFn_add (U t) C',Lp.coeFn_add (U t+C') (Z t)]
        with x hd hx hz h₁ h₂
      change H' (t,x) = (X l t x).snd+C' x+(ρ t x)⁻¹ • L D t x at hd
      change Z t x = (ρ t x)⁻¹ • L D t x at hz
      change (U t+C') x = U t x+C' x at h₁
      change (U t+C'+Z t) x = (U t+C') x+Z t x at h₂
      rw [h₂,h₁,hx,hz]
      exact hd
    rw [eLpNorm_congr_ae hSlice,← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (calc
      _ ≤ (‖U t‖+‖C'‖)+‖Z t‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith only [hB])

end ChaplyginBlowup.Acoustic
