import ChaplyginBlowup.AcousticFiniteFeedbackProductReadout
import ChaplyginBlowup.AcousticFixedFeedbackProduct
import ChaplyginBlowup.AcousticFixedFeedbackTimeJets
import ChaplyginBlowup.AcousticFiniteFeedbackCoefficientData
import ChaplyginBlowup.AcousticPressureMultiplierContinuity
import ChaplyginBlowup.AcousticFinitePressureOrderedSource

/-! The same-order pressure equation contains the original force, the
two differentiated feedbacks, and the original density commutator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- The signed vector part of the actual velocity feedback. -/
theorem velocityFeedback_snd_split
    (a R : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) (u : Space) :
    (weightedVelocityAcousticSource a R c γ v z (energyPairMap (0,u))).snd =
      -(((2:ℝ) • velocityJacobian v z-γ z • ContinuousLinearMap.id ℝ Space) u)+
        ⟪v z,conjugatingLogGradient a R z.2⟫ • u := by
  rw [weightedVelocityAcousticSource_apply]
  change (((γ z+⟪v z,conjugatingLogGradient a R z.2⟫) • ContinuousLinearMap.id ℝ Space-
    (2:ℝ) • velocityJacobian v z) u) = _
  simp only [sub_apply,smul_apply,id_apply,add_smul]
  abel

set_option maxHeartbeats 34000000 in
private theorem AcousticFinitePressureSpatialData.raw_eq_ordered_of_feedback_products
    {T a R κ : ℝ} (hT : 0 < T) {m : ℕ}
    {c γ f : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
    {H : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A Y.source H)
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hW₀ : W [] = Y.energyTrace)
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo m X)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = conjugatingWeight a R x • F (t,x))
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x))
    (hRaw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) :
    let I := Icc (0:ℝ) T
    let Q (s : I) (x : Space) := weightedKineticPressureFeedback a R c v (s,x)
    let K (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
    let V (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    (∃ L : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m L ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        L [] t x = Q (projIcc 0 T hT.le t) x (traceToLp hT.le (W []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT.le t
        let l := w.map axis
        ∀ᵐ x ∂(volume : Measure Space), L l t x = Q s x (W l s x)+
          acousticFeedbackCommutatorWord (Q s) (fun j => W j s) w x) →
    (∃ L : List Space → TimeL2 T EnergySpace,
      HasTimeL2SpatialWeakDerivativesTo m L ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        L [] t x = K (projIcc 0 T hT.le t) x (traceToLp hT.le (V []) t x)) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT.le t
        let l := w.map axis
        ∀ᵐ x ∂(volume : Measure Space), L l t x = K s x (V l s x)+
          acousticFeedbackCommutatorWord (K s) (fun j => V j s) w x) →
    ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
      let s := projIcc 0 T hT.le t
      let l := w.map axis
      let Cq := acousticFeedbackCommutatorWord (Q s) (fun j => W j s) w
      let Cu := acousticFeedbackCommutatorWord (K s) (fun j => V j s) w
      ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (D.raw l) t x = (X l t x).snd+
          (-(velocitySkew v (t,x)) (W l s x).snd+
            conjugatingPressureSource (c (t,x)) (W l s x).fst (v (t,x)) (W l s x).snd
              (conjugatingLogGradient a R x))+
          (-(((2:ℝ) • velocityJacobian v (t,x)-γ (t,x) • ContinuousLinearMap.id ℝ Space) (U l s x))+
            ⟪v (t,x),conjugatingLogGradient a R x⟫ • U l s x)+
          ((Cq x).snd+(Cu x).snd) := by
  intro I Q K V hLdata hAdata
  obtain ⟨L,hL,hL₀,hLrep⟩ := hLdata
  obtain ⟨A₁,hA₁,hA₀,hArep⟩ := hAdata
  let τ := timeMeasure T
  let p := projIcc 0 T hT.le
  let e := slabSpatialSlices T
  let vectorMap := acousticVectorL2.compLpL 2 τ
  let Z (l : List Space) := vectorMap ((X+L+A₁) l)
  let H₁ (l : List Space) := e.symm (D.raw l)
  have hZ : HasTimeL2SpatialWeakDerivativesTo m Z := ((hX.add hL).add hA₁).map acousticVectorL2
    (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  have hH : HasTimeL2SpatialWeakDerivativesTo m H₁ := by
    intro l d hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [e,H₁,LinearIsometryEquiv.apply_symm_apply] using D.raw_spatial l d hl
  have hSum (l : List Space) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      Z l t x = (X l t x).snd+(L l t x).snd+(A₁ l t x).snd := by
    filter_upwards [acousticVectorL2.coeFn_compLpL ((X+L+A₁) l),
      Lp.coeFn_add (X l+L l) (A₁ l),Lp.coeFn_add (X l) (L l)] with t h₀ h₁ h₂
    change Z l t = acousticVectorL2 ((X l+L l+A₁ l) t) at h₀
    change (X l+L l+A₁ l) t = (X l+L l) t+A₁ l t at h₁
    change (X l+L l) t = X l t+L l t at h₂
    rw [h₀,h₁,h₂]
    filter_upwards [acousticVectorL2_ae (X l t+L l t+A₁ l t),
      Lp.coeFn_add (X l t+L l t) (A₁ l t),Lp.coeFn_add (X l t) (L l t)] with x h₃ h₄ h₅
    change (X l t+L l t+A₁ l t) x = (X l t+L l t) x+A₁ l t x at h₄
    change (X l t+L l t) x = X l t x+L l t x at h₅
    rw [h₃,h₄,h₅]
    rfl
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hBase : H₁ [] = Z [] := by
    apply Lp.ext
    filter_upwards [hRaw,hX₀,hSum [],hL₀,hA₀,hTime,hu,traceToLp_ae hT.le (U []),
      traceToLp_ae hT.le (W []),traceToLp_ae hT.le (V [])] with t hraw hx hsum hqt hkt ht hUt hcut hWt hVt
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : p t = s := projIcc_of_mem hT.le s.property
    change traceToLp hT.le (U []) t = U [] (p t) at hcut
    change traceToLp hT.le (W []) t = W [] (p t) at hWt
    change traceToLp hT.le (V []) t = V [] (p t) at hVt
    rw [hWt,hs,hW₀] at hqt
    rw [hVt,hs] at hkt
    rw [hcut,hs] at hUt
    apply Lp.ext
    filter_upwards [hraw,hx,hsum,hqt,hkt,hUt,Y.trace_rep s,acousticVectorInsert_ae (U [] s)]
      with x hrawx hxx hsumx hqx hkx hux hwx hIx
    have hpT : (projIcc 0 T hT.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self ht))
    change L [] t x = weightedKineticPressureFeedback a R c v (projIcc 0 T hT.le t,x)
      (Y.energyTrace s x) at hqx
    change A₁ [] t x = weightedVelocityAcousticSource a R c γ v (projIcc 0 T hT.le t,x)
      (V [] s x) at hkx
    rw [hpT] at hqx hkx
    change Y.state.kineticPair (t,x) = Y.energyTrace s x at hwx
    change V [] s x = energyPairMap (0,U [] s x) at hIx
    change H₁ [] t x = _ at hrawx
    rw [hrawx,hsumx,hxx,hqx,hkx,← hwx,hIx,hux,weightedKineticPressureFeedback_snd]
    rw [velocityFeedback_snd_split]
    unfold weightedPressureBase
    simp only [sub_apply,smul_apply,id_apply,add_smul]
    abel
  intro w hw
  let l := w.map axis
  have hl : l.length ≤ m := by simpa only [l,List.length_map] using hw
  have he := hH.eq_of_base hZ hBase l hl hl
  filter_upwards [hSum l,hLrep w hw,hArep w hw,hTime] with t hsum hqt hkt ht
  let s := p t
  have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self ht))
  filter_upwards [hsum,hqt,hkt,acousticVectorInsert_ae (U l s)] with x hsumx hqx hkx hIx
  change V l s x = energyPairMap (0,U l s x) at hIx
  change H₁ l t x = _
  rw [he,hsumx,hqx,hkx,hIx]
  change (X l t x).snd+((Q s x (W l s x)).snd+
      (acousticFeedbackCommutatorWord (Q s) (fun j => W j s) w x).snd)+
      ((K s x (energyPairMap (0,U l s x))).snd+
        (acousticFeedbackCommutatorWord (K s) (fun j => V j s) w x).snd) = _
  have hQeq : weightedPressureOperator a R c v (s,x) = weightedPressureOperator a R c v (t,x) :=
    congrArg (fun r : ℝ => weightedPressureOperator a R c v (r,x)) hs
  have hKeq : K s x = weightedVelocityAcousticSource a R c γ v (t,x) :=
    congrArg (fun r : ℝ => weightedVelocityAcousticSource a R c γ v (r,x)) hs
  rw [weightedKineticPressureFeedback_snd,hQeq,weightedPressureOperator_apply,hKeq,velocityFeedback_snd_split]
  abel

set_option maxHeartbeats 34000000 in
/-- Read the exact ordered raw pressure terms of (3.64) from the original
finite pressure data. The external force, sound field and recovered
velocity keep their original zeroth representatives. -/
theorem AcousticFinitePressureSpatialData.raw_eq_ordered_physicalFeedbacks
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R κ P : ℝ} (hT : 0 < T) (hR : 0 < R) (hP : 2 ≤ P) {m : ℕ} (hm : 5 ≤ m)
    {c γ f : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
    {H : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A Y.source H)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (hRange : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ∈ Icc P⁻¹ P)
    (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => Γ l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) (hW₀ : W [] = Y.energyTrace)
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo m X)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = conjugatingWeight a R x • F (t,x))
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x))
    (hRaw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) :
    let I := Icc (0:ℝ) T
    let Q (s : I) (x : Space) := weightedKineticPressureFeedback a R c v (s,x)
    let K (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
    let V (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
      let s := projIcc 0 T hT.le t
      let l := w.map axis
      let Cq := acousticFeedbackCommutatorWord (Q s) (fun j => W j s) w
      let Cu := acousticFeedbackCommutatorWord (K s) (fun j => V j s) w
      ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (D.raw l) t x = (X l t x).snd+
          (-(velocitySkew v (t,x)) (W l s x).snd+
            conjugatingPressureSource (c (t,x)) (W l s x).fst (v (t,x)) (W l s x).snd
              (conjugatingLogGradient a R x))+
          (-(((2:ℝ) • velocityJacobian v (t,x)-γ (t,x) • ContinuousLinearMap.id ℝ Space) (U l s x))+
            ⟪v (t,x),conjugatingLogGradient a R x⟫ • U l s x)+
          ((Cq x).snd+(Cu x).snd) := by
  intro I Q K V
  have hV (s : I) : HasSpatialWeakDerivativesTo m (fun l => V l s) := by
    intro l d hl
    exact IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) (hU s l d hl)
      (energyPairMap.comp (inr ℝ ℝ Space))
  obtain ⟨⟨hK,hKJ⟩,⟨hQ,hQJ⟩⟩ := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR 0 hv hc hγ B Γ (fun t l d hl => hB t l d (by omega))
    (fun t l d hl => hΓ t l d (by omega)) hB₀ hΓ₀
  obtain ⟨_,_,hCoeff⟩ := exists_physicalFeedbackCoefficientWords_of_finite_background basis
  have hQdata := hCoeff (a := a) hR hP m c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀
    staticPressureFeedbackMap Q hQ (fun _ => Or.inl ⟨rfl,rfl⟩) m (by omega) le_rfl
  have hKdata := hCoeff (a := a) hR hP m c γ v hRange hc hv hγ B Γ E hB hΓ hB₀ hΓ₀
    staticScalarFeedbackMap K hK (fun _ => Or.inr (Or.inr ⟨rfl,rfl⟩)) m (by omega) le_rfl
  have hLdata := exists_finiteFeedback_timeJets_with_commutator basis hT.le hR hm
    staticPressureFeedbackMap Q hQ hQJ W hW hQdata.1
    (fun s w hw => ⟨(hQdata.2 s).1 _ (by simpa only [List.length_map] using hw),(hQdata.2 s).2 w hw⟩)
  have hAdata := exists_finiteFeedback_timeJets_with_commutator basis hT.le hR hm
    staticScalarFeedbackMap K hK hKJ V hV hKdata.1
    (fun s w hw => ⟨(hKdata.2 s).1 _ (by simpa only [List.length_map] using hw),(hKdata.2 s).2 w hw⟩)
  exact D.raw_eq_ordered_of_feedback_products (a := a) hT Y U W hW₀ X hX hX₀ hu hRaw hLdata hAdata

set_option maxHeartbeats 9000000 in
/-- Read the same original pressure equation using the bounded fixed-order
coefficient words supplied by the fixed background trace. -/
theorem AcousticFinitePressureSpatialData.raw_eq_fixed_ordered_physicalFeedbacks
    {T a R κ : ℝ} (hT : 0 < T) (hR : 0 < R) {m : ℕ}
    {c γ f : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
    {H : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A Y.source H)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => B l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) (hW₀ : W [] = Y.energyTrace)
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo m X)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = conjugatingWeight a R x • F (t,x))
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x))
    (hRaw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) :
    let I := Icc (0:ℝ) T
    let Q (s : I) (x : Space) := weightedKineticPressureFeedback a R c v (s,x)
    let K (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
    let V (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂timeMeasure T,
      let s := projIcc 0 T hT.le t
      let l := w.map axis
      let Cq := acousticFeedbackCommutatorWord (Q s) (fun j => W j s) w
      let Cu := acousticFeedbackCommutatorWord (K s) (fun j => V j s) w
      ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (D.raw l) t x = (X l t x).snd+
          (-(velocitySkew v (t,x)) (W l s x).snd+
            conjugatingPressureSource (c (t,x)) (W l s x).fst (v (t,x)) (W l s x).snd
              (conjugatingLogGradient a R x))+
          (-(((2:ℝ) • velocityJacobian v (t,x)-γ (t,x) • ContinuousLinearMap.id ℝ Space) (U l s x))+
            ⟪v (t,x),conjugatingLogGradient a R x⟫ • U l s x)+
          ((Cq x).snd+(Cu x).snd) := by
  intro I Q K V
  have hV (s : I) : HasSpatialWeakDerivativesTo m (fun l => V l s) := by
    intro l d hl
    exact IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) (hU s l d hl)
      (energyPairMap.comp (inr ℝ ℝ Space))
  obtain ⟨⟨hK,hKJ⟩,⟨hQ,hQJ⟩⟩ := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR m hv hc hγ B Γ hB hΓ hB₀ hΓ₀
  have hLdata := exists_fixedFeedback_timeJets_with_commutator hT.le Q hQ hQJ W hW
  have hAdata := exists_fixedFeedback_timeJets_with_commutator hT.le K hK hKJ V hV
  exact D.raw_eq_ordered_of_feedback_products (a := a) hT Y U W hW₀ X hX hX₀ hu hRaw hLdata hAdata

set_option maxHeartbeats 15000000 in
/-- For the fixed-order step, the original pressure readout uses bounded
coefficient words and the same-order velocity. Its two commutators
only require the previous order of the fields. -/
theorem AcousticFinitePressureSpatialData.raw_eq_ordered_physicalFeedbacks_of_bounded_words
    {T a R κ Dq Du : ℝ} (hT : 0 < T) (hR : 0 < R) (hDq : 0 ≤ Dq) (hDu : 0 ≤ Du) {m : ℕ}
    {c γ f : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    {hρ : ∀ t, MemLp (fun x => (c (t,x))⁻¹) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (fun x => (c (z.1,x))⁻¹)) z.2) ∞ (labelSlabMeasure T)}
    {H : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T m κ (fun t x => (c (t,x))⁻¹) hρ A Y.source H)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hγ : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => γ (t,x)))
    (B : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => B l t))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hΓ₀ : ∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x))
    (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) (hW₀ : W [] = Y.energyTrace)
    (X : List Space → TimeL2 T EnergySpace) (hX : HasTimeL2SpatialWeakDerivativesTo m X)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = conjugatingWeight a R x • F (t,x))
    (hu : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x))
    (hRaw : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x)))
    (hQcap : ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w ≠ [] → w.length ≤ m → ∀ x,
      ‖orderedDerivative (w.map axis) (fun y => weightedKineticPressureFeedback a R c v (t,y)) x‖ ≤ Dq)
    (hKcap : ∀ (t : Icc (0:ℝ) T) (w : List (Fin 3)), w ≠ [] → w.length ≤ m → ∀ x,
      ‖orderedDerivative (w.map axis) (fun y => weightedVelocityAcousticSource a R c γ v (t,y)) x‖ ≤ Du) :
    let I := Icc (0:ℝ) T
    let Q (s : I) (x : Space) := weightedKineticPressureFeedback a R c v (s,x)
    let K (s : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (s,x)
    let V (l : List Space) := acousticVectorInsert.compLeftContinuous ℝ I (U l)
    let τ := timeMeasure T
    let p := projIcc 0 T hT.le
    ∀ w : List (Fin 3), w.length ≤ m →
    ∃ Cq Cu : TimeL2 T EnergySpace,
      ‖Cq‖ ≤ (2:ℝ)^w.length*Dq*‖timeSpatialWordControl
        (fun j => traceToLp hT.le (W j)) (w.length-1)‖ ∧
      ‖Cu‖ ≤ (2:ℝ)^w.length*Du*‖timeSpatialWordControl
        (fun j => traceToLp hT.le (V j)) (w.length-1)‖ ∧
      ∀ᵐ t ∂τ,
      let s := p t
      let l := w.map axis
      ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (D.raw l) t x = (X l t x).snd+
          (-(velocitySkew v (t,x)) (W l s x).snd+
            conjugatingPressureSource (c (t,x)) (W l s x).fst (v (t,x)) (W l s x).snd
              (conjugatingLogGradient a R x))+
          (-(((2:ℝ) • velocityJacobian v (t,x)-γ (t,x) • ContinuousLinearMap.id ℝ Space) (U l s x))+
            ⟪v (t,x),conjugatingLogGradient a R x⟫ • U l s x)+
          ((Cq t x).snd+(Cu t x).snd) := by
  intro I Q K V τ p w hw
  have hV (s : I) : HasSpatialWeakDerivativesTo m (fun l => V l s) := by
    intro l d hl
    exact IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) (hU s l d hl)
      (energyPairMap.comp (inr ℝ ℝ Space))
  obtain ⟨⟨hK,hKJ⟩,⟨hQ,hQJ⟩⟩ := pressureFeedback_continuousBoundedSpatialDerivatives_of_background
    (a := a) hR m hv hc hγ B Γ hB hΓ hB₀ hΓ₀
  obtain ⟨L,hL,hL₀,hLC⟩ := exists_fixedFeedback_timeJets_and_commutator hT.le hDq Q hQ hQJ hQcap W hW
  obtain ⟨A₁,hA₁,hA₀,hAC⟩ := exists_fixedFeedback_timeJets_and_commutator hT.le hDu K hK hKJ hKcap V hV
  choose Cq hCq hLrep hCQ using hLC
  choose Cu hCu hArep hCU using hAC
  have hL' (w : List (Fin 3)) (hw : w.length ≤ m) : ∀ᵐ t ∂τ,
      ∀ᵐ x ∂volume, L (w.map axis) t x = Q (p t) x (W (w.map axis) (p t) x)+
        acousticFeedbackCommutatorWord (Q (p t)) (fun j => W j (p t)) w x := by
    filter_upwards [hCq w hw,hLrep w hw] with t ha hb
    filter_upwards [ha,hb] with x hx h
    rw [h,hx]
  have hA' (w : List (Fin 3)) (hw : w.length ≤ m) : ∀ᵐ t ∂τ,
      ∀ᵐ x ∂volume, A₁ (w.map axis) t x = K (p t) x (V (w.map axis) (p t) x)+
        acousticFeedbackCommutatorWord (K (p t)) (fun j => V j (p t)) w x := by
    filter_upwards [hCu w hw,hArep w hw] with t ha hb
    filter_upwards [ha,hb] with x hx h
    rw [h,hx]
  have hRead := D.raw_eq_ordered_of_feedback_products (a := a) hT Y U W hW₀ X hX hX₀ hu hRaw
    ⟨L,hL,hL₀,hL'⟩ ⟨A₁,hA₁,hA₀,hA'⟩
  refine ⟨Cq w hw,Cu w hw,hCQ w hw,hCU w hw,?_⟩
  filter_upwards [hCq w hw,hCu w hw,hRead w hw] with t hq hu hData
  filter_upwards [hq,hu,hData] with x hqx hux he
  simpa only [hqx,hux] using he

end ChaplyginBlowup.Acoustic
