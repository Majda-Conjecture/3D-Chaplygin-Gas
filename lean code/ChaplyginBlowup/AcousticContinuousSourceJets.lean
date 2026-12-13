import ChaplyginBlowup.AcousticScalarResidual
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! Differentiate the actual velocity forcing and mass source under
finite-order time continuity of the physical coefficient multipliers. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

local notation "AcousticFibre" => WithLp 2 (ℝ × Space)

set_option maxHeartbeats 3600000 in
theorem exists_weightedAcousticExogenous_jets_of_continuousMultiplier {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hC : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    let I := Icc (0:ℝ) T
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    ∀ (hK : ∀ t, ContDiff ℝ ∞ (K t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hK t) b (hb t) l)) →
    ∃ X : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo n X ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        X [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hK s) b (hb s)
        let V (j : List Space) := (acousticVectorInsert.compLpL 2 (timeMeasure T) (U j)) t
        X l t = J l t+orderedJetProduct A V l := by
  intro I K hK b hb hCont
  let τ := timeMeasure T
  let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U l)
  have hInsert (e : Space) {x y : SpatialL2} (h : IsSpatialWeakDerivative e x y) :
      IsSpatialWeakDerivative e (acousticVectorInsert x) (acousticVectorInsert y) :=
    IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) h
      (energyPairMap.comp (inr ℝ ℝ Space))
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := hU.map acousticVectorInsert hInsert
  have hProduct := exists_timeL2_spatialJets_of_continuousMultiplier (E := AcousticFibre)
    hT.le n K hK b hb hCont V hV
  rcases hProduct with ⟨D,hD,hVal,hDRep⟩
  refine ⟨J+D,hJ.add hD,?_,?_⟩
  · have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    have hv : ∀ᵐ t ∂τ, V [] t = acousticVectorInsert (U [] t) :=
      acousticVectorInsert.coeFn_compLpL (U [])
    filter_upwards [Lp.coeFn_add (J []) (D []),hJ₀,hU₀,hDRep,hv,hTime]
      with t hSum hJt hUt hDt hVt ht
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    have hDrep : ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = K s x (energyPairMap (0,u (t,x))) := by
      change ∀ᵐ x ∂(volume : Measure Space), D [] t x =
        K (projIcc 0 T hT.le t) x (V [] t x) at hDt
      rw [hs,hVt] at hDt
      filter_upwards [hDt,acousticVectorInsert_ae (U [] t),hUt] with x hx hIns hUtx
      rw [hx,hIns,hUtx]
    change ∀ᵐ x ∂(volume : Measure Space), (J []+D []) t x = _
    change (J []+D []) t = J [] t+D [] t at hSum
    rw [hSum]
    filter_upwards [Lp.coeFn_add (J [] t) (D [] t),hJt,hDrep] with x hsum hJx hDx
    change (J [] t+D [] t) x = _
    change (J [] t+D [] t) x = J [] t x+D [] t x at hsum
    rw [hsum,hJx,hDx]
    change energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)) +
      weightedVelocityAcousticSource a R c γ v (t,x) (energyPairMap (0,u (t,x))) = _
    exact weightedVelocityAcousticSource_add_input (a := a) (R := R) (c := c) (γ := γ) (f := f)
      (v := v) (u := u) (F := F) (z := (t,x)) (hC t (Ioc_subset_Icc_self ht) x)
  · intro l hl
    filter_upwards [Lp.coeFn_add (J l) (D l),hVal l hl] with t ht hd
    let s := projIcc 0 T hT.le t
    let A := spatialOrderedMultiplier (hK s) b (hb s)
    change D l t = orderedJetProduct A (fun j => V j t) l at hd
    change (J l+D l) t = J l t+D l t at ht
    exact ht.trans (congrArg (J l t + ·) hd)

set_option maxHeartbeats 9200000 in
theorem exists_desymmetricScalar_jets_of_continuousMultiplier {T : ℝ} (hT : 0 < T) (n : ℕ)
    {c f : SpaceTime → ℝ} (D : List Space → TimeL2 T EnergySpace)
    (hD : HasTimeL2SpatialWeakDerivativesTo n D)
    (hD₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (D [] t x).fst = c (t,x)^2*f (t,x))
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let U (l : List Space) := acousticScalarL2.compLpL 2 τ (D l)
    ∀ (hP : ∀ t, ContDiff ℝ ∞ (P t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (P t) x‖ ≤ b l),
      (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hP t) b (hb t) l)) →
      ∃ X : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
        HasTimeL2SpatialWeakDerivativesTo n X ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x = f (t,x)) ∧
        ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
          X l t = orderedJetProduct (spatialOrderedMultiplier (hP s) b (hb s)) (fun j => U j t) l := by
  intro τ I P U hP b hb hCont
  have hU : HasTimeL2SpatialWeakDerivativesTo n U :=
    hD.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  obtain ⟨X,hX,hSlices,hRep⟩ := exists_timeL2_spatialJets_of_continuousMultiplier hT.le n P hP b hb hCont U hU
  refine ⟨X,hX,?_,hSlices⟩
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), t ∈ Ioo (0:ℝ) T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hD₀,hRep,acousticScalarL2.coeFn_compLpL (D []),hTime]
    with t hDt hXt hUt hI
  let s : I := ⟨t,Ioo_subset_Icc_self hI⟩
  have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  change U [] t = acousticScalarL2 (D [] t) at hUt
  rw [hs,hUt] at hXt
  filter_upwards [hDt,hXt,acousticScalarL2_ae (D [] t)] with x hd hx hu
  have hX : acousticScalarL2 (D [] t) x = (D [] t x).fst := hu
  rw [hx,hX,hd]
  change (c (t,x)^2)⁻¹*(c (t,x)^2*f (t,x)) = f (t,x)
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 (hc s x)),one_mul]

set_option maxHeartbeats 15500000 in
theorem exists_kineticScalarFeedback_jets_of_continuousMultiplier {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} {F : SpaceTime → ℝ}
    (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (U : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (t,x)
    MemLp F 2 (τ.prod volume) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F (t,x) = X [] t x+
      weightedScalarOperator a R c γ v (t,x) ((U [] t x).fst,(U [] t x).snd)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hQ t) b (hb t) l)) →
    ∃ G : List Space → SpaceTime → ℝ,
      G [] = F ∧ (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < n → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        let C := acousticScalarL2 (spatialWeakCommutator A (fun j => U j t) l)
        ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((U l t x).fst,(U l t x).snd)+C x := by
  intro τ I Q hF hBase hQ b hb hCont
  obtain ⟨D,hD,hSlices,hD₀⟩ := exists_timeL2_spatialJets_of_continuousMultiplier hT.le n Q hQ b hb hCont U hU
  let E (l : List Space) := acousticScalarL2.compLpL 2 τ (D l)
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hE : HasTimeL2SpatialWeakDerivativesTo n E :=
    hD.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  let W := X+E
  have hWT (l : List Space) : ∀ᵐ t ∂τ, W l t = X l t+acousticScalarL2 (D l t) := by
    filter_upwards [Lp.coeFn_add (X l) (E l),acousticScalarL2.coeFn_compLpL (D l)]
      with t ht hd
    change W l t = X l t+E l t at ht
    change E l t = acousticScalarL2 (D l t) at hd
    rw [ht,hd]
  have hW₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), W [] t x = F (t,x) := by
    filter_upwards [hWT [],hD₀,hBase,hTime] with t ht hD hF₀ hI
    let s : I := ⟨t,Ioc_subset_Icc_self hI⟩
    rw [show projIcc 0 T hT.le t = s from projIcc_of_mem hT.le s.property] at hD
    rw [ht]
    filter_upwards [hD,hF₀,acousticScalarL2_ae (D [] t),Lp.coeFn_add (X [] t) (acousticScalarL2 (D [] t))]
      with x hd hf he hs
    rw [hs,Pi.add_apply,he,hd,hf]
    rfl
  obtain ⟨G,hG₀,hG,hRep,hDer⟩ := exists_slabScalarSpatialJet_representatives n W (hX.add hE) hF hW₀
  refine ⟨G,hG₀,hG,hDer,?_⟩
  intro l hl
  filter_upwards [hWT l,hSlices l hl,hRep l,hTime] with t ht hDt hGt hI
  let s := projIcc 0 T hT.le t
  let A := spatialOrderedMultiplier (hQ s) b (hb s)
  let C := acousticScalarL2 (spatialWeakCommutator A (fun j => U j t) l)
  have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self hI))
  have hMem : MemLp (Q s) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (hQ s).continuous.aestronglyMeasurable (b [])
      (Eventually.of_forall (hb s []))
  have hA : A [] = spatialCoefficientL2 hMem := spatialOrderedMultiplier_nil (hQ s) b (hb s) hMem
  change D l t = spatialWeakOrderedProduct A (fun j => U j t) l at hDt
  rw [hDt,spatialWeakOrderedProduct_eq,map_add] at ht
  rw [ht] at hGt
  filter_upwards [hGt,acousticScalarL2_ae (A [] (U l t)),spatialCoefficientL2_ae hMem (U l t),
    Lp.coeFn_add (X l t) (acousticScalarL2 (A [] (U l t))+C),
    Lp.coeFn_add (acousticScalarL2 (A [] (U l t))) C]
    with x hg hp ha hSum hAdd
  change G l (t,x) = X l t x+weightedScalarOperator a R c γ v (t,x) ((U l t x).fst,(U l t x).snd)+C x
  rw [← hg,hSum,Pi.add_apply,hAdd,Pi.add_apply,hp,hA,ha]
  change X l t x+
    ((weightedKineticScalarFeedback a R c γ v ((s:ℝ),x) (U l t x)).fst+C x) = _
  rw [weightedKineticScalarFeedback_fst,hs,add_assoc]

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.exists_weightedMassSource_jets_of_continuousMultipliers {T a R : ℝ} {hT : 0 < T}
    {c f f' : SpaceTime → ℝ} {v J u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) (n : ℕ)
    (D U : List Space → TimeL2 T EnergySpace)
    (hD : HasTimeL2SpatialWeakDerivativesTo n D) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      U [] t x = Y.state.kineticPair (t,x)) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let S := weightedScalarBase a R c f u
    let F (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (p z,q z)
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) H →
    ∀ (hP : ∀ t, ContDiff ℝ ∞ (P t)) (hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (bP bQ : List Space → ℝ)
      (hbP : ∀ t l x, ‖orderedDerivative l (P t) x‖ ≤ bP l)
      (hbQ : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ bQ l),
    (∀ l : List Space, l.length ≤ n → Continuous
      (fun t => spatialOrderedMultiplier (hP t) bP (hbP t) l)) →
    (∀ l : List Space, l.length ≤ n → Continuous
      (fun t => spatialOrderedMultiplier (hQ t) bQ (hbQ t) l)) →
    ∃ (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      HasTimeL2SpatialWeakDerivativesTo n X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < n → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let D' (j : List Space) := acousticScalarL2.compLpL 2 τ (D j)
        X l t = orderedJetProduct (spatialOrderedMultiplier (hP s) bP (hbP s)) (fun j => D' j t) l) ∧
      ∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) bQ (hbQ s)
        let C := acousticScalarL2 (spatialWeakCommutator A (fun j => U j t) l)
        ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((U l t x).fst,(U l t x).snd)+C x := by
  intro τ I γ p q S F H P Q hD₀ hF hH hEq hP hQ bP bQ hbP hbQ hPC hQC
  obtain ⟨X,hX,hX₀,hXS⟩ := exists_desymmetricScalar_jets_of_continuousMultiplier hT n D hD hD₀ hC hP bP hbP hPC
  have hS := Y.massSource_eq_weightedScalar (a := a) (R := R) (f := f) (u := u) hF hH hEq
  have hBase : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F (t,x) = X [] t x+
      weightedScalarOperator a R c γ v (t,x) ((U [] t x).fst,(U [] t x).snd) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hS,hX₀,hU₀] with t ht hx hu
    filter_upwards [ht,hx,hu] with x htx hxx hux
    change F (t,x) = H (t,x) at htx
    rw [htx,hxx,hux]
    rfl
  have hF₂ : MemLp F 2 (τ.prod volume) := slabVolume_eq_prod T ▸ hF
  obtain ⟨G,hG₀,hG,hDer,hR⟩ := exists_kineticScalarFeedback_jets_of_continuousMultiplier hT n X U hX hU
    hF₂ hBase hQ bQ hbQ hQC
  exact ⟨X,G,hX,hG₀,hG,hDer,hXS,hR⟩

end ChaplyginBlowup.Acoustic
