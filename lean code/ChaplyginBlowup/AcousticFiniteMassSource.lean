import ChaplyginBlowup.AcousticFiniteScalarGamma
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.AcousticFiniteScalarSourceSplit

/-! The original weighted mass source and its finite ordered derivatives.
Keep the actual scalar external term, weight feedback, and residual product. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 24000000 in
/-- Read the scalar source in the original weak mass equation as the sum of
its actual desymmetrized external part and the two finite feedback products.
The two ordered products keep their coefficient derivatives explicitly. -/
private theorem AcousticDriveSolution.exists_finite_weightedMassSource_spatialJets_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin : ℝ} {hT : 0 < T} (hR : 0 < R) (hMin : 0 < cMin) {m : ℕ}
    {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) (hU₀ : U [] = Y.energyTrace)
    (D : List Space → TimeL2 T EnergySpace) (hD : HasTimeL2SpatialWeakDerivativesTo m D) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let S := weightedScalarBase a R c f u
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c 0 v (t,x)
    let A (t : I) (x : Space) := scalarGammaFeedbackMap (γ (t,x))
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (5 ≤ m ∨ ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    ∃ (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
      (N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
      (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → ℝ) =ᵐ[volume] fun x => orderedDerivative l (P t) x (z x)) ∧
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (N l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (Q t) x (z x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ m → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        X l t = orderedJetProduct (fun j => M j s)
          (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) l) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂τ,
        let s := projIcc 0 T hT.le t
        let l := w.map axis
        let V (j : List Space) := U j s
        let C := spatialWeakCommutator (fun j => N j s) V l
        let E := ((commutatorPartitions w).map fun p x =>
          orderedDerivative (p.1.map axis) (A s) x (V (p.2.map axis) x)).sum
        ∀ᵐ x ∂(volume : Measure Space),
          G l (t,x) = X l t x+weightedScalarOperator a R c γ v (t,x) ((V l x).fst,(V l x).snd)+
            ((C x).fst+(E x).fst) := by
  intro I τ γ F S H P Q A hγ Γ hΓ hΓ₀ hMode hD₀ hF hH hEquation
  obtain ⟨hP,hPj,hQ,hQj⟩ := weightedScalar_coefficients_of_finite_background
    (a := a) hR hMin m hc hv hLo B hB hB₀
  let W (l : List Space) := traceToLp hT.le (U l)
  let M₀ := acousticScalarL2.compLpL 2 τ
  let E (l : List Space) := M₀ (D l)
  have hE : HasTimeL2SpatialWeakDerivativesTo m E :=
    hD.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  have hW : HasTimeL2SpatialWeakDerivativesTo m W := by
    intro l e hl
    filter_upwards [traceToLp_ae hT.le (U l),traceToLp_ae hT.le (U (e::l))] with t ht he
    change W l t = U l (projIcc 0 T hT.le t) at ht
    change W (e::l) t = U (e::l) (projIcc 0 T hT.le t) at he
    rw [ht,he]
    exact hU (projIcc 0 T hT.le t) l e hl
  obtain ⟨M,X,hM,hX,hX₀,hXS⟩ :=
    exists_timeL2_spatialJets_of_finiteMultiplier_with_slices hT.le m P hP hPj E hE
  obtain ⟨N,V,hN,hV,hV₀,hVS⟩ :=
    exists_timeL2_spatialJets_of_finiteMultiplier_with_slices hT.le m Q hQ hQj W hW
  obtain ⟨Z,hZ,hZ₀,hZS⟩ := hMode.elim
    (fun h => exists_weightedScalarGamma_timeJets basis hT.le h hγ Γ hΓ hΓ₀ U hU)
    (fun h => exists_weightedScalarGamma_fixedTimeJets hT.le m hγ Γ h hΓ₀ U hU)
  let L (l : List Space) := X l+M₀ (V l)+M₀ (Z l)
  have hL : HasTimeL2SpatialWeakDerivativesTo m L :=
    (hX.add (hV.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space)))).add
      (hZ.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space)))
  have hSlice (l : List Space) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      L l t x = X l t x+(V l t x).fst+(Z l t x).fst := by
    filter_upwards [Lp.coeFn_add (X l+M₀ (V l)) (M₀ (Z l)),Lp.coeFn_add (X l) (M₀ (V l)),
      acousticScalarL2.coeFn_compLpL (V l),acousticScalarL2.coeFn_compLpL (Z l)] with t ht hu hv' hz'
    change L l t = (X l+M₀ (V l)) t+M₀ (Z l) t at ht
    change (X l+M₀ (V l)) t = X l t+M₀ (V l) t at hu
    change M₀ (V l) t = acousticScalarL2 (V l t) at hv'
    change M₀ (Z l) t = acousticScalarL2 (Z l t) at hz'
    rw [ht,hu,hv',hz']
    filter_upwards [Lp.coeFn_add (X l t+acousticScalarL2 (V l t)) (acousticScalarL2 (Z l t)),
      Lp.coeFn_add (X l t) (acousticScalarL2 (V l t)),acousticScalarL2_ae (V l t),
      acousticScalarL2_ae (Z l t)] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄]
    rfl
  have hEq := Y.massSource_eq_weightedScalar (a := a) (R := R) (f := f) (u := u) hF hH hEquation
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hL₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), L [] t x = F (t,x) := by
    filter_upwards [hSlice [],hX₀,hV₀,hZ₀,traceToLp_ae hT.le (U []),
      acousticScalarL2.coeFn_compLpL (D []),hD₀,hTime,Measure.ae_ae_of_ae_prod hEq]
      with t hl hx hv' hz' hw hd hExt ht hF'
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change E [] t = acousticScalarL2 (D [] t) at hd
    change W [] t = U [] (projIcc 0 T hT.le t) at hw
    rw [hs,hd] at hx
    rw [hw,hs,hU₀] at hv'
    rw [hw,hs,hU₀] at hz'
    filter_upwards [hl,hx,hv',hz',acousticScalarL2_ae (D [] t),hExt,Y.trace_rep s,hF']
      with x hlx hxx hvx hzx hdx hEx hUx hFx
    change acousticScalarL2 (D [] t) x = (D [] t x).fst at hdx
    change F (t,x) = H (t,x) at hFx
    rw [hlx,hxx,hdx,hEx,hvx,hzx,← hUx,hFx]
    have hC : c (t,x) ≠ 0 := (hMin.trans_le (hLo s x)).ne'
    change (c (t,x)^2)⁻¹*(c (t,x)^2*S (t,x))+
      (weightedKineticScalarFeedback a R c 0 v (t,x) (Y.state.kineticPair (t,x))).fst+
      (scalarGammaFeedbackMap (γ (t,x)) (Y.state.kineticPair (t,x))).fst = H (t,x)
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hC),one_mul,
      weightedKineticScalarFeedback_fst,scalarGammaFeedbackMap_apply]
    change S (t,x)+weightedScalarOperator a R c 0 v (t,x) (Y.state.p (t,x),Y.state.q (t,x))+
      2*γ (t,x)*Y.state.p (t,x) =
        S (t,x)+weightedScalarOperator a R c γ v (t,x) (Y.state.p (t,x),Y.state.q (t,x))
    simp only [weightedScalarOperator_apply,Pi.zero_apply,mul_zero,zero_mul,zero_add]
    abel
  have hF₂ : MemLp F 2 (τ.prod volume) := slabVolume_eq_prod T ▸ hF
  obtain ⟨G,hG₀,hG,hGrep,hGd⟩ := exists_slabScalarSpatialJet_representatives m L hL hF₂ hL₀
  refine ⟨M,N,X,G,hM,hN,hX,hG₀,hG,hGd,hXS,?_⟩
  intro w hw
  let l := w.map axis
  have hLen : l.length ≤ m := by simpa only [l,List.length_map] using hw
  let Iw := (derivativePartitions l).toFinset
  have hWrep : ∀ᵐ t ∂τ, ∀ j ∈ Iw, W j.2 t = U j.2 (projIcc 0 T hT.le t) :=
    Iw.eventually_all.mpr fun j _ => traceToLp_ae hT.le (U j.2)
  filter_upwards [hGrep l,hSlice l,hVS l hLen,hZS w hw,hWrep,hTime] with t hg hl hv' hz' hw' ht
  let s := projIcc 0 T hT.le t
  have hs : (s:ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self ht))
  have hVt : V l t = orderedJetProduct (fun j => N j s) (fun j => U j s) l := by
    rw [hv']
    unfold orderedJetProduct
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    change N j.1 s (W j.2 t) = N j.1 s (U j.2 s)
    rw [hw' j (List.mem_toFinset.mpr hj)]
  have hSplit := weightedScalar_orderedFeedback_split (a := a) (R := R) (γ := γ)
    s N (hN [] (Nat.zero_le m) s) U w
  filter_upwards [hg,hl,hz',hSplit] with x hgx hlx hzx hSx
  have hSplit' : ((orderedJetProduct (fun j => N j s) (fun j => U j s) l) x).fst+
      (matrixProductWord (A s) (fun j => U j s) w x).fst = _ := hSx
  have hOp : weightedScalarOperator a R c γ v (s,x) = weightedScalarOperator a R c γ v (t,x) :=
    congrArg (fun r : ℝ => weightedScalarOperator a R c γ v (r,x)) hs
  rw [← hgx,hlx,hVt,hzx,add_assoc,hSplit',hOp]
  abel

set_option maxHeartbeats 24000000 in
/-- Read the scalar source in the original weak mass equation as the sum of
its actual desymmetrized external part and the two finite feedback products.
The two ordered products keep their coefficient derivatives explicitly. -/
theorem AcousticDriveSolution.exists_finite_weightedMassSource_spatialJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin : ℝ} {hT : 0 < T} (hR : 0 < R) (hMin : 0 < cMin) {m : ℕ} (hm : 5 ≤ m)
    {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) (hU₀ : U [] = Y.energyTrace)
    (D : List Space → TimeL2 T EnergySpace) (hD : HasTimeL2SpatialWeakDerivativesTo m D) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let S := weightedScalarBase a R c f u
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c 0 v (t,x)
    let A (t : I) (x : Space) := scalarGammaFeedbackMap (γ (t,x))
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Γ l t)) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    ∃ (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
      (N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
      (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → ℝ) =ᵐ[volume] fun x => orderedDerivative l (P t) x (z x)) ∧
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (N l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (Q t) x (z x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ m → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        X l t = orderedJetProduct (fun j => M j s)
          (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) l) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂τ,
        let s := projIcc 0 T hT.le t
        let l := w.map axis
        let V (j : List Space) := U j s
        let C := spatialWeakCommutator (fun j => N j s) V l
        let E := ((commutatorPartitions w).map fun p x =>
          orderedDerivative (p.1.map axis) (A s) x (V (p.2.map axis) x)).sum
        ∀ᵐ x ∂(volume : Measure Space),
          G l (t,x) = X l t x+weightedScalarOperator a R c γ v (t,x) ((V l x).fst,(V l x).snd)+
            ((C x).fst+(E x).fst) := by
  intro I τ γ F S H P Q A hγ Γ hΓ hΓ₀ hD₀ hF hH hEquation
  exact AcousticDriveSolution.exists_finite_weightedMassSource_spatialJets_aux basis hR hMin Y hc hv hLo B hB hB₀ U hU hU₀ D hD
    hγ Γ hΓ hΓ₀ (Or.inl hm) hD₀ hF hH hEquation

set_option maxHeartbeats 24000000 in
/-- Read the scalar source in the original weak mass equation as the sum of
its actual desymmetrized external part and the two finite feedback products.
The two ordered products keep their coefficient derivatives explicitly. -/
theorem AcousticDriveSolution.exists_fixed_weightedMassSource_spatialJets
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {T a R cMin : ℝ} {hT : 0 < T} (hR : 0 < R) (hMin : 0 < cMin) {m : ℕ}
    {c f f' : SpaceTime → ℝ} {v u J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (B : List Space → Trace T EnergySpace)
    (hB : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => B l t))
    (hB₀ : ∀ t, (B [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) (hU₀ : U [] = Y.energyTrace)
    (D : List Space → TimeL2 T EnergySpace) (hD : HasTimeL2SpatialWeakDerivativesTo m D) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let F (z : SpaceTime) := Y.source.p z+2*γ z*Y.state.p z
    let S := weightedScalarBase a R c f u
    let H (z : SpaceTime) := S z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let Q (t : I) (x : Space) := weightedKineticScalarFeedback a R c 0 v (t,x)
    let A (t : I) (x : Space) := scalarGammaFeedbackMap (γ (t,x))
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Γ : List Space → Trace T (HilbertSpatialL2 ℝ)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => Γ l t)) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (D [] t x).fst = c (t,x)^2*S (t,x)) →
    MemLp F 2 (slabVolume T) → MemLp H 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) H →
    ∃ (M : List Space → Trace T (HilbertSpatialL2 ℝ →L[ℝ] HilbertSpatialL2 ℝ))
      (N : List Space → Trace T (EnergySpace →L[ℝ] EnergySpace))
      (X : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (G : List Space → SpaceTime → ℝ),
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (M l t z : Space → ℝ) =ᵐ[volume] fun x => orderedDerivative l (P t) x (z x)) ∧
      (∀ l : List Space, l.length ≤ m → ∀ t z,
        (N l t z : Space → AcousticFibre) =ᵐ[volume] fun x => orderedDerivative l (Q t) x (z x)) ∧
      HasTimeL2SpatialWeakDerivativesTo m X ∧ G [] = F ∧
      (∀ l, MemLp (G l) 2 (τ.prod volume)) ∧
      (∀ l e, l.length < m → IsSlabWeakSpatialDerivative (Ioo 0 T) e (G l) (G (e::l))) ∧
      (∀ l : List Space, l.length ≤ m → ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
        X l t = orderedJetProduct (fun j => M j s)
          (fun j => (acousticScalarL2.compLpL 2 τ (D j)) t) l) ∧
      ∀ w : List (Fin 3), w.length ≤ m → ∀ᵐ t ∂τ,
        let s := projIcc 0 T hT.le t
        let l := w.map axis
        let V (j : List Space) := U j s
        let C := spatialWeakCommutator (fun j => N j s) V l
        let E := ((commutatorPartitions w).map fun p x =>
          orderedDerivative (p.1.map axis) (A s) x (V (p.2.map axis) x)).sum
        ∀ᵐ x ∂(volume : Measure Space),
          G l (t,x) = X l t x+weightedScalarOperator a R c γ v (t,x) ((V l x).fst,(V l x).snd)+
            ((C x).fst+(E x).fst) := by
  intro I τ γ F S H P Q A hγ Γ hΓ hΓ₀ hD₀ hF hH hEquation
  exact AcousticDriveSolution.exists_finite_weightedMassSource_spatialJets_aux basis hR hMin Y hc hv hLo B hB hB₀ U hU hU₀ D hD
    hγ Γ (fun t l e hl => hΓ t l e (hl.trans_le (by omega))) hΓ₀ (Or.inr hΓ) hD₀ hF hH hEquation

end ChaplyginBlowup.Acoustic
