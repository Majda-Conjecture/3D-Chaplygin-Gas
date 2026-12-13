import ChaplyginBlowup.AcousticFixedJacobiValueCoefficients
import ChaplyginBlowup.AcousticFixedJacobiValueTrace
import ChaplyginBlowup.AcousticFixedSoundRatioTrace

/-! Identify the fixed-order continuous trace with the value source in
the original weak decomposition on the same acoustic solution. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff Distributions ENNReal LineDeriv

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "Dℂ" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 24000000 in
private theorem PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace_of_physicalSlices
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n ≤ b → ∀ {c γ β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (K : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ K ≤ P^a₀ →
    ∀ (G₁ : MassSlabL2 T (fun z => (c z)⁻¹)) (Z : TimeL2 T ScalarL2) (Q : Fin 3 → TimeL2 T ScalarL2),
    let L := complexifySpatialL2.compLpL 2 τ
    (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) →
    (∀ j, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) j) =ᵐ[volume] Q j t) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G₁ (t,x) i =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        (besselGradientL2 j.2 (if j.1 then L Z t else L (Q j.2) t) x).re) →
    ∃ U : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => U l t)) ∧
      U [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (U []) t x = G₁ (t,x)) ∧
      ‖spatialSobolevTraceSize U (n+1)‖ ≤ P^d*prev.sobolevSize n := by
  obtain ⟨d₁,hInput⟩ := PhysicalInverseSpatialReadout.exists_fixedSoundRatioTrace A b a₀
  obtain ⟨d₂,hCoeff⟩ := exists_fixedJacobiValueCoefficient_bounds A b a₀
  let H := ∑ i : Fin 3, ‖spatialAxisInsert i‖
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (18*H) (by norm_num : (1:ℝ)<2)
  refine ⟨4*(b+1)+d₂+d₁+k,?_⟩
  intro T a R P hT hR hP ha n hn c γ β f X v F G J Y prev I τ hRange hv hc hγ Bg Γ K
    hBg hΓ hBg₀ hΓ₀ hLow G₁ Z Q L hZ hQ hGraph
  have hBackground : (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (3:ℝ)^(b+3))).trans hLow
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize K (b+2))]
  obtain ⟨B,hB,hB₀,hBrep,hBnorm⟩ := hInput hT hP hn J Y prev hc hv hRange Bg hBg hBg₀ hBackground
  obtain ⟨hA,hAjet,hAcap⟩ := hCoeff hR hP ha hn hRange hv hc hγ Bg Γ K hBg hΓ hBg₀ hΓ₀ hLow
  let U (j : Bool × Fin 3) : AcousticFibre →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (if j.1 then WithLp.fstL 2 ℝ ℝ Space else
      (EuclideanSpace.proj j.2 : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
  let V (j : Bool × Fin 3) (l : List Space) : Trace T Sobolev.SpatialL2 :=
    ((U j).compLpL 2 (volume : Measure Space)).compLeftContinuous ℝ I (B l)
  have hU (j : Bool × Fin 3) : ‖U j‖ ≤ 1 := by
    apply (U j).opNorm_le_bound zero_le_one
    intro x
    rcases j with ⟨flag,i⟩
    cases flag
    · change ‖(x.snd i : ℂ)‖ ≤ 1*‖x‖
      simpa only [Complex.norm_real,one_mul] using
        (PiLp.norm_apply_le x.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x)
    · change ‖(x.fst : ℂ)‖ ≤ 1*‖x‖
      simpa only [Complex.norm_real,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) x
  have hV (j : Bool × Fin 3) (t : I) : HasSpatialWeakDerivativesTo n (fun l => V j l t) :=
    fun l e hl => (hB t l e hl).compLpL (U j)
  have hV₀ (j : Bool × Fin 3) : V j [] (leftEndpoint hT.le) = 0 := by
    change (U j).compLpL 2 (volume : Measure Space) (B [] (leftEndpoint hT.le)) = 0
    rw [hB₀,map_zero]
  have hVrep (j : Bool × Fin 3) (t : I) : ∀ᵐ x ∂(volume : Measure Space),
      V j [] t x = ((if j.1 then c (t,x)*Y.state.p (t,x) else Y.state.q (t,x) j.2 : ℝ) : ℂ) := by
    filter_upwards [(U j).coeFn_compLpL (B [] t),hBrep t] with x hx hb
    change V j [] t x = U j (B [] t x) at hx
    rw [hx,hb]
    rcases j with ⟨flag,i⟩
    cases flag <;> rfl
  let M := P^d₁*prev.sobolevSize n
  have hM : 0 ≤ M := (norm_nonneg _).trans hBnorm
  have hVnorm (j : Bool × Fin 3) (t : I) (l : List (Fin 3)) (hl : l.length ≤ n) :
      ‖V j (l.map axis) t‖ ≤ M := by
    have hCap := ((U j).norm_compLpL_le (p := 2) (μ := (volume : Measure Space))).trans (hU j)
    have h := norm_coordinate_traceWord_le_sobolevTraceSize B hl l.get
    rw [List.ofFn_get] at h
    change ‖(U j).compLpL 2 (volume : Measure Space) (B (l.map axis) t)‖ ≤ M
    exact ((((U j).compLpL 2 (volume : Measure Space)).le_of_opNorm_le hCap _).trans_eq (one_mul _)).trans
      (((B (l.map axis)).norm_coe_le_norm t).trans (h.trans hBnorm))
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  choose E hE hE₀ hErep hEnorm using fun i => exists_fixedJacobiValue_coordinateTrace (a := a) (R := R) (v := v)
    hT.le i n V hV hV₀ (pow_nonneg hP₀ d₂) hM hVnorm (hA i) (hAjet i) (hAcap i)
  have hZeq (j : Fin 3) : ∀ᵐ t ∂τ, traceExtension hT.le (V (true,j) []) t = L Z t :=
    traceExtension_eq_complexify_timeL2_of_rep hT (V (true,j) []) Z
      (fun z => c z*Y.state.p z) (hVrep (true,j)) hZ
  have hQeq (j : Fin 3) : ∀ᵐ t ∂τ, traceExtension hT.le (V (false,j) []) t = L (Q j) t :=
    traceExtension_eq_complexify_timeL2_of_rep hT (V (false,j) []) (Q j)
      (fun z => Y.state.q z j) (hVrep (false,j)) (hQ j)
  have hSame (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      traceExtension hT.le (E i []) t x = G₁ (t,x) i :=
    by
      filter_upwards [hGraph i,ae_all_iff.mpr hZeq,ae_all_iff.mpr hQeq,ae_timeInterior T] with t ht hz hq htI
      let s := projIcc 0 T hT.le t
      have hs : (s : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le (Ioo_subset_Icc_self htI))
      filter_upwards [hErep i s,ht] with x he hx
      change E i [] s x = _
      rw [he,hx,hs]
      apply Finset.sum_congr rfl
      intro j _
      rcases j with ⟨flag,j⟩
      cases flag
      · exact congrArg (fun z : Sobolev.SpatialL2 =>
          jacobiBesselValueCoefficient a R v i (false,j) (t,x)*(besselGradientL2 j z x).re) (hq j)
      · exact congrArg (fun z : Sobolev.SpatialL2 =>
          jacobiBesselValueCoefficient a R v i (true,j) (t,x)*(besselGradientL2 j z x).re) (hz j)
  let C₁ := (2:ℝ)^(3*(n+1))*18*(P^d₂*M)
  obtain ⟨E₁,hE₁,hE₁₀,hE₁rep,hNorm⟩ := exists_jacobiPhysicalValue_sobolevTraceBound hT (n+1)
    G₁ E hE hE₀ hSame (B := fun _ => C₁) (fun _ => by dsimp only [C₁]; positivity) hEnorm
  refine ⟨E₁,hE₁,hE₁₀,hE₁rep,hNorm.trans ?_⟩
  have hn₀ : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
  have h₂ : (2:ℝ)^(4*(n+1)) ≤ P^(4*(b+1)) := (pow_le_pow_left₀ zero_le_two hP _).trans
    (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hn)))
  rw [← Finset.sum_mul]
  change (2:ℝ)^(n+1)*(H*C₁) ≤ _
  calc
    _ = (2:ℝ)^(4*(n+1))*P^d₂*P^d₁*(18*H)*prev.sobolevSize n := by
      dsimp only [C₁,M]
      rw [show 4*(n+1) = (n+1)+3*(n+1) by omega,pow_add]
      ring
    _ ≤ (P^(4*(b+1))*P^d₂*P^d₁*P^k)*prev.sobolevSize n :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))
        (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)) (by positivity) (by positivity)) hn₀
    _ = _ := by rw [← pow_add,← pow_add,← pow_add]

set_option maxHeartbeats 24000000 in
/-- Gain one spatial order for the actual `G₁` of the same solution at
every fixed predecessor order, preserving the zero left endpoint. -/
theorem PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n ≤ b → ∀ {c γ β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (K : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ K ≤ P^a₀ →
    ∀ (G₁ : MassSlabL2 T (fun z => (c z)⁻¹)) (W : Fin 3 → TimeL2 T Sobolev.SpatialL2)
      (Z : TimeL2 T ScalarL2) (Q : Fin 3 → TimeL2 T ScalarL2),
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let L := complexifySpatialL2.compLpL 2 τ
    (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) →
    (∀ j, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) j) =ᵐ[volume] Q j t) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (W i t x).re = G₁ (t,x) i) →
    (∀ t ∈ I, ∀ i j, boundedSobolevCoefficient 0 (C t i j)) →
    (∀ t ∈ I, ∀ i, boundedSobolevCoefficient 0 (g t i)) →
    (∀ i, ∀ᵐ t ∂τ, Dℂ (W i t) =
      (∑ j, smulLeftCLM ℂ (C t i j) (∂_{axis j} (physicalBesselDist (Dℂ (L Z t)))))+
        smulLeftCLM ℂ (g t i) (physicalBesselDist (∑ j, ∂_{axis j} (Dℂ (L (Q j) t))))) →
    ∃ U : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => U l t)) ∧
      U [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (U []) t x = G₁ (t,x)) ∧
      ‖spatialSobolevTraceSize U (n+1)‖ ≤ P^d*prev.sobolevSize n := by
  obtain ⟨d,hTrace⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace_of_physicalSlices A b a₀
  refine ⟨d,?_⟩
  intro T a R P hT hR hP ha n hn c γ β f X v F G J Y prev I τ hRange hv hc hγ Bg Γ K
    hBg hΓ hBg₀ hΓ₀ hLow G₁ W Z Q C g L hZ hQ hW hC hg hGraph
  have hFormula (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G₁ (t,x) i =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        (besselGradientL2 j.2 (if j.1 then L Z t else L (Q j.2) t) x).re := by
    filter_upwards [hW i,hGraph i,ae_timeInterior T] with t hRep hEq ht
    have hI : t ∈ I := Ioo_subset_Icc_self ht
    have hCalc := jacobiBesselValue_slice_real_of_distribution (a := a) (R := R) (v := v) i
      (fun j => if j.1 then L Z t else L (Q j.2) t) (L Z t) (W i t) (fun j => L (Q j) t)
      (fun _ => rfl) (fun _ => rfl) (hC t hI i) (hg t hI i) hEq
    filter_upwards [hCalc,hRep] with x hx h
    exact h.symm.trans hx
  exact hTrace (a := a) (R := R) (c := c) (γ := γ) (β := β) (f := f)
    (X := X) (v := v) (F := F) (G := G) hT hR hP ha hn J Y prev hRange hv hc hγ Bg Γ K
    hBg hΓ hBg₀ hΓ₀ hLow G₁ Z Q hZ hQ hFormula

set_option maxHeartbeats 24000000 in
theorem PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace_of_finiteSlices
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    ∀ {n : ℕ}, n ≤ b → ∀ {c γ β f : SpaceTime → ℝ} {X v F : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f F) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (K : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ K ≤ P^a₀ →
    ∀ (G₁ : MassSlabL2 T (fun z => (c z)⁻¹)) (W : Fin 3 → TimeL2 T Sobolev.SpatialL2)
      (Z : TimeL2 T ScalarL2) (Q : Fin 3 → TimeL2 T ScalarL2),
    let C (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let g (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let L := complexifySpatialL2.compLpL 2 τ
    (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) →
    (∀ j, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) j) =ᵐ[volume] Q j t) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (W i t x).re = G₁ (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ,
      ∃ (hC : ∀ j, MemLp (C t i j) ⊤ (volume : Measure Space))
        (hg : MemLp (g t i) ⊤ (volume : Measure Space)),
        W i t = (∑ j, scalarCoefficientL2 (hC j) (besselGradientL2 j (L Z t)))+
          scalarCoefficientL2 hg (besselDivergenceL2 (fun j => L (Q j) t))) →
    ∃ U : List Space → Trace T TimeSobolev.SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => U l t)) ∧
      U [] (leftEndpoint hT.le) = 0 ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (U []) t x = G₁ (t,x)) ∧
      ‖spatialSobolevTraceSize U (n+1)‖ ≤ P^d*prev.sobolevSize n := by
  obtain ⟨d,hTrace⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace_of_physicalSlices A b a₀
  refine ⟨d,?_⟩
  intro T a R P hT hR hP ha n hn c γ β f X v F G J Y prev I τ hRange hv hc hγ Bg Γ K
    hBg hΓ hBg₀ hΓ₀ hLow G₁ W Z Q C g L hZ hQ hW hGraph
  have hFormula (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G₁ (t,x) i =
      ∑ j : Bool × Fin 3, jacobiBesselValueCoefficient a R v i j (t,x) *
        (besselGradientL2 j.2 (if j.1 then L Z t else L (Q j.2) t) x).re := by
    filter_upwards [hW i,hGraph i] with t hRep ht
    obtain ⟨hC,hg,hEq⟩ := ht
    let A (j : Fin 3) := scalarCoefficientL2 (hC j) (besselGradientL2 j (L Z t))
    let Q' (j : Fin 3) := besselGradientL2 j (L (Q j) t)
    let D := scalarCoefficientL2 hg (besselDivergenceL2 (fun j => L (Q j) t))
    have hSum := Lp.coeFn_fun_finsetSum Finset.univ A
    have hA (j : Fin 3) := scalarCoefficientL2_ae (hC j) (besselGradientL2 j (L Z t))
    have hD := scalarCoefficientL2_ae hg (besselDivergenceL2 (fun j => L (Q j) t))
    have hQsum := Lp.coeFn_fun_finsetSum Finset.univ Q'
    filter_upwards [hRep,Lp.coeFn_add (∑ j,A j) D,hSum,ae_all_iff.mpr hA,hD,hQsum]
      with x hx hAdd hS hTerm hD' hQ'
    change (∑ j,A j) x = ∑ j,A j x at hS
    change D x = g t i x * (∑ j,Q' j) x at hD'
    change (∑ j,Q' j) x = ∑ j,Q' j x at hQ'
    rw [← hx,hEq]
    change Complex.reCLM (((∑ j,A j)+D) x) = _
    rw [show ((∑ j,A j)+D) x = (∑ j,A j) x+D x from hAdd,hS,hD',hQ',map_add,map_sum]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true]
    rw [mul_sum,map_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      change Complex.reCLM (A j x) = _
      rw [show A j x = _ from hTerm j]
      simp [C,Complex.mul_re]
    · apply Finset.sum_congr rfl
      intro j _
      change Complex.reCLM ((jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℂ)*Q' j x) = _
      simp [Q',jacobiBesselValueCoefficient,Complex.mul_re]
  exact hTrace (a := a) (R := R) (c := c) (γ := γ) (β := β) (f := f)
    (X := X) (v := v) (F := F) (G := G) hT hR hP ha hn J Y prev hRange hv hc hγ Bg Γ K
    hBg hΓ hBg₀ hΓ₀ hLow G₁ Z Q hZ hQ hFormula

end ChaplyginBlowup.Acoustic
