import ChaplyginBlowup.AcousticMassSourceSpatialJets
import ChaplyginBlowup.AcousticWeakSourceIdentity
import ChaplyginBlowup.AcousticOrderedEnergyReadout

/-! Split the original scalar source into its explicit principal
multipliers and lower commutator, on the actual kinetic derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

def weightedKineticScalarFeedback (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  (energyPairMap.comp (inl ℝ ℝ Space)).comp
    ((weightedScalarOperator a R c γ v z).comp
      ((WithLp.fstL 2 ℝ ℝ Space).prod (WithLp.sndL 2 ℝ ℝ Space)))

@[simp] theorem weightedKineticScalarFeedback_fst (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (w : AcousticFibre) :
    (weightedKineticScalarFeedback a R c γ v z w).fst =
      weightedScalarOperator a R c γ v z (w.fst,w.snd) := rfl

theorem weightedScalarOperator_sub_static_apply (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (p : ℝ) (q : Space) :
    let g := conjugatingLogGradient a R z.2
    weightedScalarOperator a R c γ v z (p,q)-
        weightedScalarOperator a R (fun _ => 1) (fun _ => 0) (fun _ => 0) z (p,q) =
      (2*γ z+⟪v z,g⟫)*p-((c z)⁻¹-1)*⟪g,q⟫ := by
  intro g
  simp [weightedScalarOperator_apply,conjugatingScalarSource,g] <;> ring

set_option maxHeartbeats 4500000 in
theorem AcousticDriveSolution.massSource_eq_weightedScalar {T a R : ℝ} {hT : 0 < T}
    {c f f' : SpaceTime → ℝ} {v J u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let S := weightedScalarBase a R c f u
    let b (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (p z,q z)
    MemLp b 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    b =ᵐ[(timeMeasure T).prod volume] d := by
  intro γ p q S b d hb hd hEq
  letI : IsLocallyFiniteMeasure (slabVolume T) := by
    unfold slabVolume
    infer_instance
  have hb' : LocallyIntegrableOn b (Ioo 0 T ×ˢ (univ : Set Space)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable (by norm_num))
  have hd' : LocallyIntegrableOn d (Ioo 0 T ×ˢ (univ : Set Space)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hd.locallyIntegrable (by norm_num))
  rw [← slabVolume_eq_prod]
  exact WeakBalanceOn.source_ae_eq isOpen_Ioo hb' hd' Y.mass_equation hEq

set_option maxHeartbeats 15500000 in
theorem exists_kineticScalarFeedback_spatialJets {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} {F : SpaceTime → ℝ}
    (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (U : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c γ v (t,x)
    MemLp F 2 (τ.prod volume) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F (t,x) = X [] t x+
      weightedScalarOperator a R c γ v (t,x) ((U [] t x).fst,(U [] t x).snd)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (b : List Space → ℝ) (L : List Space → ℝ≥0)
      (hb : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ b l),
    (∀ l t s x, ‖orderedDerivative l (Q t) x-orderedDerivative l (Q s) x‖ ≤ L l*dist t s) →
    ∃ G : List Space → SpaceTime → ℝ,
      G [] = F ∧ (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < n → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      ∀ l, ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) b (hb s)
        let C := acousticScalarL2 (spatialWeakCommutator A (fun j => U j t) l)
        ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((U l t x).fst,(U l t x).snd)+C x := by
  intro τ I Q hF hBase hQ b L hb hL
  obtain ⟨D,hD,hSlices,hD₀⟩ := exists_timeL2_spatialJets_of_localMultiplier hT.le n Q hQ b L hb hL U hU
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
    rw [hs,Pi.add_apply,he,hd,hf] <;> rfl
  obtain ⟨G,hG₀,hG,hRep,hDer⟩ := exists_slabScalarSpatialJet_representatives n W (hX.add hE) hF hW₀
  refine ⟨G,hG₀,hG,hDer,?_⟩
  intro l
  filter_upwards [hWT l,hSlices l,hRep l,hTime] with t ht hDt hGt hI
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
theorem AcousticDriveSolution.exists_weightedMassSource_spatialJets {T a R : ℝ} {hT : 0 < T}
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
      (bP bQ : List Space → ℝ) (LP LQ : List Space → ℝ≥0)
      (hbP : ∀ t l x, ‖orderedDerivative l (P t) x‖ ≤ bP l)
      (hbQ : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ bQ l),
    (∀ l t s x, ‖orderedDerivative l (P t) x-orderedDerivative l (P s) x‖ ≤ LP l*dist t s) →
    (∀ l t s x, ‖orderedDerivative l (Q t) x-orderedDerivative l (Q s) x‖ ≤ LQ l*dist t s) →
    ∃ (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      HasTimeL2SpatialWeakDerivativesTo n X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < n → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l, ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let D' (j : List Space) := acousticScalarL2.compLpL 2 τ (D j)
        X l t = orderedJetProduct (spatialOrderedMultiplier (hP s) bP (hbP s)) (fun j => D' j t) l) ∧
      ∀ l, ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hQ s) bQ (hbQ s)
        let C := acousticScalarL2 (spatialWeakCommutator A (fun j => U j t) l)
        ∀ᵐ x ∂(volume : Measure Space), G l (t,x) = X l t x+
          weightedScalarOperator a R c γ v (t,x) ((U l t x).fst,(U l t x).snd)+C x := by
  intro τ I γ p q S F H P Q hD₀ hF hH hEq hP hQ bP bQ LP LQ hbP hbQ hLP hLQ
  obtain ⟨X,hX,hX₀,hXS⟩ := exists_desymmetricScalar_spatialJets hT n D hD hD₀ hC hP bP LP hbP hLP
  have hS := Y.massSource_eq_weightedScalar (a := a) (R := R) (f := f) (u := u) hF hH hEq
  have hBase : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F (t,x) = X [] t x+
      weightedScalarOperator a R c γ v (t,x) ((U [] t x).fst,(U [] t x).snd) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hS,hX₀,hU₀] with t ht hx hu
    filter_upwards [ht,hx,hu] with x htx hxx hux
    change F (t,x) = H (t,x) at htx
    rw [htx,hxx,hux] <;> rfl
  have hF₂ : MemLp F 2 (τ.prod volume) := slabVolume_eq_prod T ▸ hF
  obtain ⟨G,hG₀,hG,hDer,hR⟩ := exists_kineticScalarFeedback_spatialJets hT n X U hX hU
    hF₂ hBase hQ bQ LQ hbQ hLQ
  exact ⟨X,G,hX,hG₀,hG,hDer,hXS,hR⟩

set_option maxHeartbeats 8000000 in
theorem ordinaryScalarResidual_le {T a R C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} {G e : SpaceTime → ℝ} (W : Variables ℝ)
    (X Y : TimeL2 T (HilbertSpatialL2 ℝ)) (D : ℝ → HilbertSpatialL2 ℝ)
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      G (t,x) = X t x+weightedScalarOperator a R c γ v (t,x) (W.p (t,x),W.q (t,x))+D t x)
    (he : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), e (t,x) = Y t x)
    (hD : ∀ᵐ t ∂timeMeasure T, ‖D t‖ ≤ C) :
    let I := Ioo (0:ℝ) T
    let S := extendTime I (fun z => 2*γ z*W.p z)
    let F (z : SpaceTime) := conjugatingScalarSource (c z) (W.p z) (v z) (W.q z) (conjugatingLogGradient a R z.2)
    ordinaryNorm (timeMeasure T) (G+e-S-F) ≤
      ENNReal.ofReal (Real.sqrt T*(‖X‖+‖Y‖)+T*C) := by
  intro I S F
  apply ordinaryNorm_le_of_slice_norms hT hC _ X Y
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ I := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hG,he,hD,hTime] with t hGt het ht htI
  have hSlice : (fun x => (G+e-S-F) (t,x)) =ᵐ[volume] (X t+Y t+D t : HilbertSpatialL2 ℝ) := by
    filter_upwards [hGt,het,Lp.coeFn_add (X t) (Y t),Lp.coeFn_add (X t+Y t) (D t)]
      with x hg hx h₁ h₂
    have hs : S (t,x) = 2*γ (t,x)*W.p (t,x) := by
      change extendTime I (fun z => 2*γ z*W.p z) (t,x) = _
      rw [extendTime,indicator_of_mem (show (t,x) ∈ Prod.fst ⁻¹' I from htI)]
    rw [weightedScalarOperator_apply] at hg
    change (X t+Y t) x = X t x+Y t x at h₁
    change (X t+Y t+D t) x = (X t+Y t) x+D t x at h₂
    change G (t,x)+e (t,x)-S (t,x)-F (t,x) = (X t+Y t+D t) x
    rw [hg,hs,hx,h₂,h₁]
    change X t x+(2*γ (t,x)*W.p (t,x)+F (t,x))+D t x+Y t x-
      2*γ (t,x)*W.p (t,x)-F (t,x) = _
    ring
  rw [eLpNorm_congr_ae hSlice,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) ht))

end ChaplyginBlowup.Acoustic
