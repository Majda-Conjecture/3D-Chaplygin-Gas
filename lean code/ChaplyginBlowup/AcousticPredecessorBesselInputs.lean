import ChaplyginBlowup.AcousticPredecessorSoundTrace
import ChaplyginBlowup.AcousticPressureKineticFromBackground
import ChaplyginBlowup.AcousticPredecessorPressureSource
import ChaplyginBlowup.AcousticTemperedTensorTesting

/-! Transfer the scalar and potential-velocity fields of the same
predecessor to the complex time-space Sobolev norms of the Bessel
formula. The time-space fields at order zero are those used in the
original material source decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 11000000 in
theorem exists_predecessorSoundComponent_timeJets {T : ℝ} (hT : 0 < T) {n : ℕ}
    (V : List Space → Trace T EnergySpace) (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t))
    (L : AcousticFibre →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1)
    (g : SpaceTime → ℝ) (G : TimeL2 T ScalarL2)
    (hTrace : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space), L (V [] t x) = (g (t,x):ℂ))
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x = g (t,x)) :
    ∃ Z : List Space → TimeL2 T Sobolev.SpatialL2,
      Z [] = (complexifySpatialL2.compLpL 2 (timeMeasure T)) G ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧
      ∀ k : ℕ, ∀ I : List (Fin 3), I.length ≤ k →
        ‖Z (I.map axis)‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize V k‖ := by
  let I := Icc (0:ℝ) T
  let L₂ := L.compLpL 2 (volume : Measure Space)
  let W (l : List Space) : Trace T Sobolev.SpatialL2 := L₂.compLeftContinuous ℝ I (V l)
  let Z (l : List Space) := traceToLp hT.le (W l)
  have hW (t : I) : HasSpatialWeakDerivativesTo n (fun l => W l t) :=
    fun l e hl => (hV t l e hl).compLpL L
  have hZ : HasTimeL2SpatialWeakDerivativesTo n Z := (predecessor_traceToLp_spatialWord_bound hT.le W hW).1
  have hL₂ : ‖L₂‖ ≤ 1 := L.norm_compLpL_le.trans hL
  have hWnorm (l : List Space) : ‖W l‖ ≤ ‖V l‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖L₂ (V l t)‖ ≤ ‖V l‖
    exact ((L₂.le_of_opNorm_le hL₂ (V l t)).trans_eq (one_mul _)).trans ((V l).norm_coe_le_norm t)
  let B : Trace T Sobolev.SpatialL2 →L[ℝ] TimeL2 T Sobolev.SpatialL2 := traceToLp hT.le
  have hB : ‖B‖ ≤ Real.sqrt T := by
    unfold B traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine ⟨Z,?_,hZ,?_⟩
  · let E := complexifySpatialL2.compLpL 2 (timeMeasure T)
    have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0:ℝ) T :=
      (ae_timeInterior T).mono fun _ ht => Ioo_subset_Icc_self ht
    apply Lp.ext
    filter_upwards [traceToLp_ae hT.le (W []),complexifySpatialL2.coeFn_compLpL G,hTime,hG]
      with t hZt hEt ht hGt
    let t₀ : I := ⟨t,ht⟩
    change Z [] t = W [] (projIcc 0 T hT.le t) at hZt
    change E G t = complexifySpatialL2 (G t) at hEt
    rw [hZt,hEt,show projIcc 0 T hT.le t = t₀ from projIcc_of_mem hT.le ht]
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (V [] t₀),Complex.ofRealCLM.coeFn_compLpL (G t),hTrace t₀,hGt]
      with x hVx hEx hTraceX hGx
    change L₂ (V [] t₀) x = complexifySpatialL2 (G t) x
    rw [show L₂ (V [] t₀) x = L (V [] t₀ x) from hVx,hTraceX]
    change (g (t,x):ℂ) = complexifySpatialL2 (G t) x
    rw [show complexifySpatialL2 (G t) x = (G t x:ℂ) from hEx,hGx]
  · intro k w hw
    let l := w.map axis
    have hVword : ‖V l‖ ≤ ‖spatialSobolevTraceSize V k‖ := by
      simpa only [l,List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize V hw w.get
    exact (B.le_of_opNorm_le hB (W l)).trans
      (mul_le_mul_of_nonneg_left ((hWnorm l).trans hVword) (Real.sqrt_nonneg _))

set_option maxHeartbeats 22500000 in
theorem AcousticDriveSolution.exists_predecessorBesselInput_timeSobolev
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ dFixed d : ℕ,
    ∀ {T P : ℝ} (hT : 0 < T), 2 ≤ P → Real.sqrt T ≤ P^a → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f γ : SpaceTime → ℝ} {v J : SpaceTime → Space},
    ∀ (Y : AcousticDriveSolution T hT c v f J),
    let I := Icc (0:ℝ) T
    ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => G l t)) →
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j G Γ E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    ∀ (Z₀ H₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q₀ i t x = Y.state.q (t,x) i) →
    let L := complexifySpatialL2.compLpL 2 (timeMeasure T)
    let Aco (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let Low := P^dFixed*Aco b
    let High := P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)
    ∃ (Z H : List Space → TimeL2 T Sobolev.SpatialL2)
      (Q : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
      Z [] = L Z₀ ∧ H [] = L H₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n H ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Z [] t x = (c (t,x)*Y.state.p (t,x):ℝ)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, H [] t x = (c (t,x)^3*Y.state.p (t,x):ℝ)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, Q i [] t x = (Y.state.q (t,x) i:ℂ)) ∧
      (∀ (l : List (Fin 3)), l.length ≤ b → ‖Z (l.map axis)‖ ≤ Low ∧ ‖H (l.map axis)‖ ≤ Low ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ Low) ∧
      ∀ (l : List (Fin 3)), l.length ≤ n → ‖Z (l.map axis)‖ ≤ High ∧ ‖H (l.map axis)‖ ≤ High ∧
        ∀ i, ‖Q i (l.map axis)‖ ≤ High := by
  obtain ⟨d,_,hSound⟩ := exists_soundPowerPair_Sobolev_bounds_of_background A b a hb orderPower hOrderPower
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower)) (by norm_num : (1:ℝ) < 2)
  refine ⟨d*(b+1)+k+a,d+a,?_⟩
  intro T P hT hP hTs n hbn c f γ v J Y I hc hRange hv hγ G Γ E hG hΓ hG₀ hΓ₀ B hLow U W hW hW₀
    Z₀ H₀ Q₀ hZ₀ hH₀ hQ₀ L Aco Low High
  have hPpos := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hcMin : 0 < P⁻¹ := inv_pos.mpr hPpos
  have hcLo (t : I) (x : Space) : P⁻¹ ≤ c (t,x) := (hRange t x).1
  have hcSpatial (t : I) : ContDiff ℝ ∞ (fun x : Space => c (t,x)) :=
    contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  obtain ⟨Vinv,hVinv,hVinvop,hVinv₀⟩ := Y.exists_predecessorSoundPowerTrace hcMin hc hcLo hv G hG hG₀
    n W hW hW₀ (s := -1) (Or.inl rfl)
  obtain ⟨Vdirect,hVdirect,hVdirectop,hVdirect₀⟩ := Y.exists_predecessorSoundPowerTrace hcMin hc hcLo hv G hG hG₀
    n W hW hW₀ (s := 1) (Or.inr rfl)
  let Rₛ : AcousticFibre →L[ℝ] ℂ := Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ Space)
  let Rᵥ (i : Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  have hRₛ : ‖Rₛ‖ ≤ 1 := by
    apply Rₛ.opNorm_le_bound zero_le_one
    intro u
    change ‖(u.fst:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
  have hRᵥ (i : Fin 3) : ‖Rᵥ i‖ ≤ 1 := by
    apply (Rᵥ i).opNorm_le_bound zero_le_one
    intro u
    change ‖(u.snd i:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using
      (PiLp.norm_apply_le u.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u)
  have hZrep (t : I) : ∀ᵐ x ∂volume, Rₛ (Vinv [] t x) = ((c (t,x)*Y.state.p (t,x):ℝ):ℂ) :=
    (hVinv₀ t).mono fun x hx => by rw [hx,if_pos rfl] <;> rfl
  have hHrep (t : I) : ∀ᵐ x ∂volume, Rₛ (Vdirect [] t x) = ((c (t,x)^3*Y.state.p (t,x):ℝ):ℂ) :=
    (hVdirect₀ t).mono fun x hx => by
      rw [hx,if_neg (by norm_num : (1:ℝ) ≠ -1)] <;> rfl
  have hQrep (i : Fin 3) (t : I) : ∀ᵐ x ∂volume, Rᵥ i (Vinv [] t x) = (Y.state.q (t,x) i:ℂ) :=
    (hVinv₀ t).mono fun x hx => by rw [hx] <;> rfl
  obtain ⟨Z,hZBase,hZ,hZbound⟩ := exists_predecessorSoundComponent_timeJets hT Vinv hVinv Rₛ hRₛ
    (fun z => c z*Y.state.p z) Z₀ hZrep hZ₀
  obtain ⟨H,hHBase,hH,hHbound⟩ := exists_predecessorSoundComponent_timeJets hT Vdirect hVdirect Rₛ hRₛ
    (fun z => c z^3*Y.state.p z) H₀ hHrep hH₀
  choose Q hQBase hQ hQbound using fun i =>
    exists_predecessorSoundComponent_timeJets hT Vinv hVinv (Rᵥ i) (hRᵥ i)
      (fun z => Y.state.q z i) (Q₀ i) (hQrep i) (hQ₀ i)
  let P₀ : AcousticFibre →L[ℝ] AcousticFibre :=
    (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  have hPower (V : List Space → Trace T EnergySpace) {s : ℝ} (hs : |s| ≤ 3)
      (hV : ∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t))
      (hOp : ∀ (t : I), ∀ᵐ x ∂volume, V [] t x =
        (ContinuousLinearMap.id ℝ AcousticFibre+((c (t,x))^s-1) • P₀) (W [] t x)) :
      Real.sqrt T*‖spatialSobolevTraceSize V b‖ ≤ Low ∧
      Real.sqrt T*‖spatialSobolevTraceSize V n‖ ≤ High := by
    have hB := hSound hT.le hP hs (le_rfl : b ≤ b) c γ v hRange hv hcSpatial hγ
      G Γ E hG hΓ hG₀ hΓ₀ hLow U W V (fun t l e hl => hW t l e (hl.trans_le hbn))
      (fun t l e hl => hV t l e (hl.trans_le hbn)) hOp
    have hN := hSound hT.le hP hs hbn c γ v hRange hv hcSpatial hγ
      G Γ E hG hΓ hG₀ hΓ₀ hLow U W V hW hV hOp
    have hFixed := ((norms_le_coupledSobolevTraceSize b U V).2).trans hB.1
    have hTop := ((norms_le_coupledSobolevTraceSize n U V).2).trans hN.2
    have hExp : Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower) ≤ P^k :=
      hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
    constructor
    · calc
        _ ≤ P^a*(P^(d*(b+1))*Real.exp ((d:ℝ)*((b:ℝ)+1)^orderPower)*Aco b) :=
          mul_le_mul hTs hFixed (norm_nonneg _) (by positivity)
        _ ≤ P^a*(P^(d*(b+1))*P^k*Aco b) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) (norm_nonneg _)) (by positivity)
        _ = Low := by dsimp only [Low]; simp only [pow_add]; ring
    · have hPa : P^a ≤ P^(a*(n+1)) := pow_le_pow_right₀ hP₁ (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a (show 1 ≤ n+1 by omega))
      have hExpN : Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower) ≤ Real.exp (((d+a:ℕ):ℝ)*((n:ℝ)+1)^orderPower) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right d a) (by positivity)
      have hRhs : 0 ≤ Aco n+B n*Aco b := add_nonneg (norm_nonneg _)
        (mul_nonneg (by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity) (norm_nonneg _))
      calc
        _ ≤ P^(a*(n+1))*(P^(d*(n+1))*Real.exp ((d:ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)) :=
          mul_le_mul (hTs.trans hPa) hTop (norm_nonneg _) (by positivity)
        _ ≤ P^(a*(n+1))*(P^(d*(n+1))*Real.exp (((d+a:ℕ):ℝ)*((n:ℝ)+1)^orderPower)*(Aco n+B n*Aco b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hExpN (by positivity)) hRhs) (by positivity)
        _ = High := by dsimp only [High]; rw [Nat.add_mul,pow_add]; ring
  obtain ⟨hVinvlow,hVinvhigh⟩ := hPower Vinv (s := -1) (by norm_num) hVinv hVinvop
  obtain ⟨hVdirectlow,hVdirecthigh⟩ := hPower Vdirect (s := 1) (by norm_num) hVdirect hVdirectop
  have hRepresentation {V : List Space → TimeL2 T Sobolev.SpatialL2} {S : TimeL2 T ScalarL2}
      (hV : V [] = L S) {g : SpaceTime → ℝ}
      (hS : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, S t x = g (t,x)) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, V [] t x = (g (t,x):ℂ) := by
    rw [hV]
    filter_upwards [complexifySpatialL2.coeFn_compLpL S,hS] with t ht hs
    change L S t = complexifySpatialL2 (S t) at ht
    rw [ht]
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (S t),hs] with x hx hg
    change complexifySpatialL2 (S t) x = _
    exact (show complexifySpatialL2 (S t) x = (S t x:ℂ) from hx).trans (congrArg Complex.ofReal hg)
  refine ⟨Z,H,Q,hZBase,hHBase,hQBase,hZ,hH,hQ,
    hRepresentation (g := fun z => c z*Y.state.p z) hZBase hZ₀,
    hRepresentation (g := fun z => c z^3*Y.state.p z) hHBase hH₀,
    fun i => hRepresentation (g := fun z => Y.state.q z i) (hQBase i) (hQ₀ i),?_,?_⟩
  · exact fun l hl => ⟨(hZbound b l hl).trans hVinvlow,(hHbound b l hl).trans hVdirectlow,
      fun i => (hQbound i b l hl).trans hVinvlow⟩
  · exact fun l hl => ⟨(hZbound n l hl).trans hVinvhigh,(hHbound n l hl).trans hVdirecthigh,
      fun i => (hQbound i n l hl).trans hVinvhigh⟩

set_option maxHeartbeats 6500000 in
private theorem exists_timeL2_complexCoordinate {T : ℝ} {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : List Space → TimeL2 T (HilbertSpatialL2 E)) (hV : HasTimeL2SpatialWeakDerivativesTo n V)
    (L : E →L[ℝ] ℂ) (hL : ‖L‖ ≤ 1) :
    ∃ W : List Space → TimeL2 T Sobolev.SpatialL2,
      HasTimeL2SpatialWeakDerivativesTo n W ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, W [] t x = L (V [] t x)) ∧
      ∀ l, ‖W l‖ ≤ ‖V l‖ := by
  let L₂ := L.compLpL 2 (volume : Measure Space)
  let A := L₂.compLpL 2 (timeMeasure T)
  let W (l : List Space) := A (V l)
  have hNorm : ‖A‖ ≤ 1 := L₂.norm_compLpL_le.trans (L.norm_compLpL_le.trans hL)
  refine ⟨W,hV.map L₂ (fun _ _ _ h => h.compLpL L),?_,?_⟩
  · filter_upwards [L₂.coeFn_compLpL (V [])] with t ht
    change W [] t = L₂ (V [] t) at ht
    rw [ht]
    exact L.coeFn_compLpL (V [] t)
  · intro l
    exact (A.le_of_opNorm_le hNorm (V l)).trans_eq (one_mul _)

set_option maxHeartbeats 11000000 in
theorem exists_predecessorVelocity_timeJets {T : ℝ} {n : ℕ} (hT : 0 ≤ T)
    (u : SpaceTime → Space) (U : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceExtension hT (U []) t x = u (t,x)) :
    ∃ V : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2,
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (V i)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, V i [] t x = (u (t,x) i : ℂ)) ∧
      ∀ i k, k ≤ n → ∀ (l : List (Fin 3)), l.length ≤ k →
        ‖V i (l.map axis)‖ ≤ Real.sqrt T*‖spatialSobolevTraceSize U k‖ := by
  let Z (l : List Space) := traceToLp hT (U l)
  obtain ⟨hZ,hZbound⟩ := predecessor_traceToLp_spatialWord_bound hT U hU
  let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro x
    change ‖(x i : ℂ)‖ ≤ 1*‖x‖
    simpa only [Complex.norm_real,one_mul] using PiLp.norm_apply_le x i
  choose V hV hV₀ hVbound using fun i => exists_timeL2_complexCoordinate Z hZ (L i) (hL i)
  refine ⟨V,hV,?_,?_⟩
  · intro i
    filter_upwards [hV₀ i,traceToLp_ae hT (U []),hU₀] with t hv ht hu
    refine (hv.and hu).mono fun x ⟨hx,hux⟩ => ?_
    change Z [] t = traceExtension hT (U []) t at ht
    rw [hx,ht,hux] <;> rfl
  · exact fun i k hk l hl => (hVbound i (l.map axis)).trans ((hZbound k hk).2 l hl)

set_option maxHeartbeats 14500000 in
theorem exists_weightedInverseBesselForcing_timeJets {T a R : ℝ} {n : ℕ}
    (f : SpaceTime → ℝ) (F : SpaceTime → Space) (J : List Space → TimeL2 T EnergySpace)
    (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    ∃ (B : List Space → TimeL2 T Sobolev.SpatialL2)
      (V : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2),
      HasTimeL2SpatialWeakDerivativesTo n B ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (V i)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, B [] t x = (conjugatingWeight a R x*f (t,x) : ℝ)) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume,
        V i [] t x = ((conjugatingWeight a R x • F (t,x)) i : ℂ)) ∧
      ∀ k (l : List (Fin 3)), l.length ≤ k →
        ‖B (l.map axis)‖ ≤ weightedInverseSourceSobolevNorm J k ∧
        ∀ i, ‖V i (l.map axis)‖ ≤ weightedInverseSourceSobolevNorm J k := by
  let Lₛ := Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ Space)
  let Lᵥ (i : Fin 3) := Complex.ofRealCLM.comp
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  have hLₛ : ‖Lₛ‖ ≤ 1 := by
    apply Lₛ.opNorm_le_bound zero_le_one
    intro u
    change ‖(u.fst:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
  have hLᵥ (i : Fin 3) : ‖Lᵥ i‖ ≤ 1 := by
    apply (Lᵥ i).opNorm_le_bound zero_le_one
    intro u
    change ‖(u.snd i:ℂ)‖ ≤ 1*‖u‖
    simpa only [Complex.norm_real,one_mul] using
      (PiLp.norm_apply_le u.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u)
  obtain ⟨B,hB,hB₀,hBbound⟩ := exists_timeL2_complexCoordinate J hJ Lₛ hLₛ
  choose V hV hV₀ hVbound using fun i => exists_timeL2_complexCoordinate J hJ (Lᵥ i) (hLᵥ i)
  refine ⟨B,V,hB,hV,?_,?_,?_⟩
  · filter_upwards [hB₀,hJ₀] with t hb hj
    filter_upwards [hb,hj] with x hx hJx
    rw [hx,hJx] <;> rfl
  · intro i
    filter_upwards [hV₀ i,hJ₀] with t hv hj
    filter_upwards [hv,hj] with x hx hJx
    rw [hx,hJx] <;> rfl
  · intro k l hl
    have hJnorm : ‖J (l.map axis)‖ ≤ weightedInverseSourceSobolevNorm J k := by
      simpa only [List.ofFn_get] using norm_coordinateWord_le_weightedInverseSourceSobolevNorm J hl l.get
    exact ⟨(hBbound _).trans hJnorm,fun i => (hVbound i _).trans hJnorm⟩

end ChaplyginBlowup.Acoustic
