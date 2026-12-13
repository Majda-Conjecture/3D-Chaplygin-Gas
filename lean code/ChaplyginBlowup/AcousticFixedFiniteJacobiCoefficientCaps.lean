import ChaplyginBlowup.AcousticFiniteMeasurableCoefficientProduct
import ChaplyginBlowup.AcousticFixedJacobiVelocityCoefficients
import ChaplyginBlowup.FiniteAcousticBesselRemainder
import ChaplyginBlowup.FiniteJacobiStaticClampedSlabC2
import ChaplyginBlowup.FiniteJacobiMaterialCoefficientSlab

/-! Fixed-order bounds for the same coefficient rows of the regular Jacobi source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

private theorem fixedJacobiCoefficientBudget_le_pow (b a₀ d : ℕ) (K : ℝ) :
    ∃ k : ℕ, ∀ {P B : ℝ}, 2 ≤ P → 0 ≤ B → B ≤ P^a₀ →
      K*(P^(d*(b+3))*Real.exp ((d:ℝ)*((b:ℝ)+3)^3)*B) ≤ P^k := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (K*Real.exp ((d:ℝ)*((b:ℝ)+3)^3))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨d*(b+3)+e+a₀,?_⟩
  intro P B hP hB hBound
  have hP₀ := zero_le_two.trans hP
  have hScale := he.le.trans (pow_le_pow_left₀ zero_le_two hP e)
  calc
    _ = P^(d*(b+3))*(K*Real.exp ((d:ℝ)*((b:ℝ)+3)^3))*B := by ring
    _ ≤ P^(d*(b+3))*P^e*P^a₀ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hScale (by positivity)) hBound hB (by positivity)
    _ = _ := by simp only [pow_add]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 16000000 in
/-- All spatial coefficient words needed by `G₀` at the fixed predecessor
orders use a single power of the low background parameter. The material
coefficients agree with the prescribed open-slab rows and are zero outside. -/
theorem exists_fixed_finiteJacobiCoefficient_caps_of_backgroundC2 {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiffOn ℝ 2 c O → ContDiffOn ℝ 2 v O →
    let I := Icc (0:ℝ) T
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let e := momentumResidual (fun z => (c z)⁻¹) v
    (∀ t : I, ContDiff ℝ ∞ (fun x => e (t,x))) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => E l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) G Γ E ≤ P^a₀ →
    let raw (i : Fin 3) (j : Bool × Fin 3) := jacobiBesselValueCoefficient a R v i j
    let A (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : Space → ℂ :=
      let static (k : Bool × Fin 3) := fun x : Space => (raw i k (projIcc 0 T hT.le t,x):ℂ)
      let material (k : Bool × Fin 3) : Space → ℂ := if t ∈ Ioo 0 T then
        fun x => Complex.ofReal (directional (1,0) (raw i k) (t,x))+
          ∑ q : Fin 3, partialCoeff (axis q) (fun y => (raw i k (t,y):ℂ)) x*(v (t,x) q:ℂ)
        else 0
      match j with
      | .inl (false,k) => static (true,k)
      | .inl (true,k) => material (true,k)
      | .inr false => material (false,0)
      | .inr true => static (false,0)
    (∀ t : ℝ, BoundedBesselCoefficientWords (fun j x => (v (projIcc 0 T hT.le t,x) j:ℂ))) ∧
    ∀ i j,
      (∀ t, ContDiff ℝ ∞ (A i j t) ∧ MemLp (A i j t) ⊤ (volume : Measure Space)) ∧
      (∀ l : List Space, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∃ cap : List Space → ℝ, (∀ l, 0 ≤ cap l) ∧
        (∀ l, l.length ≤ b → ∀ t x, ‖orderedDerivative l (A i j t) x‖ ≤ cap l) ∧
        ∀ w : List (Fin 3), w.length ≤ b → ∀ᵐ t ∂timeMeasure T, ∀ x,
          ‖orderedDerivative (w.map axis) (A i j t) x‖ ≤ P^d := by
  obtain ⟨_,dS,hStatic⟩ := exists_finite_jacobiStaticCoefficient_clampedSlabC2 basis b a₀
  obtain ⟨_,dM,hMaterial⟩ := exists_finite_regularJacobiMaterialCoefficient_slab_contDiffTwo b a₀ hb
  obtain ⟨dV,hVelocity⟩ := exists_fixedJacobiVelocityCoefficient_bounds b a₀
  obtain ⟨K,_,hCoordinate⟩ := exists_coordinateCoefficient_wordBound_of_sobolevSlices
  obtain ⟨kS,hBoundS⟩ := fixedJacobiCoefficientBudget_le_pow b a₀ dS K
  obtain ⟨kM,hBoundM⟩ := fixedJacobiCoefficientBudget_le_pow b a₀ dM K
  let L := (3:ℝ)/2*(2:ℝ)^((b+1)^2)
  obtain ⟨kG,hBoundG⟩ := pow_unbounded_of_one_lt L (by norm_num : (1:ℝ) < 2)
  let d := max kS (max kM kG)
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha O hO hSlab c γ v hc hv I hRange hvS hcS hγS e heS hDecay
    G Γ E hG hΓ hE hG₀ hΓ₀ hE₀ hLow raw A
  let B := weightedInverseBackgroundSobolevNorm (b+2) G Γ E
  have hB : 0 ≤ B := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hBP : B ≤ P^a₀ := (le_mul_of_one_le_left hB
    (one_le_pow₀ (n := b+3) (by norm_num : (1:ℝ) ≤ 3))).trans hLow
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hBgLow : (3:ℝ)^(b+3)*‖spatialSobolevTraceSize G (b+4)‖ ≤ P^a₀ := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (3:ℝ)^(b+3))).trans hLow
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  obtain ⟨hVs,_,hVcap⟩ := hVelocity hP (n := 0) (by omega) hcS hvS G hG hG₀ hBgLow
  have hBessel (t : ℝ) : BoundedBesselCoefficientWords (fun j x => (v (projIcc 0 T hT.le t,x) j:ℂ)) := by
    let s := projIcc 0 T hT.le t
    refine finiteBesselCoefficientWords (hVs s) (fun _ k => ∑ _w : Fin k → Fin 3,P^dV) ?_
    intro j k hk x
    refine (norm_iteratedFDeriv_le_sum_coordinateWord k (hVs s j) x).trans (Finset.sum_le_sum fun w _ => ?_)
    exact hVcap j (List.ofFn w) (by simpa only [List.length_ofFn] using hk) s x
  have hPowS := pow_le_pow_right₀ hP₁ (le_max_left kS (max kM kG))
  have hPowM := pow_le_pow_right₀ hP₁ ((le_max_left kM kG).trans (le_max_right kS (max kM kG)))
  have hPowG := pow_le_pow_right₀ hP₁ ((le_max_right kM kG).trans (le_max_right kS (max kM kG)))
  obtain ⟨hCs,hCm,sC,Cjet,hCcap,hCjet⟩ := hStatic hT hP hR ha (n := b+1) (Nat.le_succ b)
    c γ v hRange (hv.mono hSlab) hvS hcS hγS G Γ E hG hΓ hG₀ hΓ₀ hLow
  obtain ⟨_,hMs,sM,Mjet,hsM,hMcap,hMm,hMjet⟩ := hMaterial hT hP hR ha (n := b+1)
    (Nat.le_succ b) hO hSlab c v hc hv hcS hvS heS hDecay G Γ E hG hE hG₀ hE₀ hLow
  obtain ⟨hGs,sG,hGcap,hGm,hGword⟩ := exists_jacobiRegularLogGradient_timeData hT a (zero_lt_one.trans_le hR)
  let H (k : ℕ) := P^(k*(b+3))*Real.exp ((k:ℝ)*((b:ℝ)+3)^3)*B
  have hH (k : ℕ) : 0 ≤ H k := by dsimp only [H]; positivity
  have hScale (k : ℕ) : P^(k*(b+1+2))*Real.exp ((k:ℝ)*(((b+1:ℕ):ℝ)+2)^3)*B = H k := by
    have he : (((b+1:ℕ):ℝ)+2) = (b:ℝ)+3 := by push_cast; ring
    rw [he] <;> rfl
  let stat (i j : Fin 3) (t : ℝ) (x : Space) :=
    (jacobiBesselValueCoefficient a R (v ∘ clampTime hT.le) i (true,j) (t,x):ℂ)
  let mat (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : Space → ℂ := if t ∈ Ioo 0 T then
    fun x => Complex.ofReal (directional (1,0) (raw i j) (t,x))+
      ∑ q : Fin 3, partialCoeff (axis q) (fun y => (raw i j (t,y):ℂ)) x*(v (t,x) q:ℂ)
    else 0
  let good (q : ℝ → Space → ℂ) :=
    (∀ t, ContDiff ℝ ∞ (q t) ∧ MemLp (q t) ⊤ (volume : Measure Space)) ∧
    (∀ l : List Space, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (q z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) ∧
    ∃ cap : List Space → ℝ, (∀ l, 0 ≤ cap l) ∧
      (∀ l, l.length ≤ b → ∀ t x, ‖orderedDerivative l (q t) x‖ ≤ cap l) ∧
      ∀ w : List (Fin 3), w.length ≤ b → ∀ᵐ t ∂timeMeasure T, ∀ x,
        ‖orderedDerivative (w.map axis) (q t) x‖ ≤ P^d
  have hStat (i j : Fin 3) : good (stat i j) := by
    have hPoint := fun (l : List Space) (hl : l.length ≤ b) => hCcap i j l (by omega)
    refine ⟨fun t => ⟨hCs t i j,memLp_top_of_bound (hCs t i j).continuous.aestronglyMeasurable
      (max 0 (sC i j [])) (Eventually.of_forall fun x => ?_)⟩,hCm i j,fun l => max 0 (sC i j l),
      fun _ => le_max_left _ _,fun l hl t x => (hPoint l hl t x).trans (le_max_right _ _),?_⟩
    · exact (hPoint [] (Nat.zero_le b) t x).trans (le_max_right _ _)
    · intro w hw
      have hJets : ∀ᵐ t ∂timeMeasure T,
          (∀ l, l.length ≤ b+2 → (Cjet i j t l : Space → ℂ) =ᵐ[volume]
            orderedDerivative l (stat i j t)) ∧
          ∀ k ≤ b+2, spatialWordMaximum (Cjet i j t) k ≤ H dS :=
        Eventually.of_forall fun t => ⟨(hCjet i j t).1,fun k hk =>
          (hCjet i j t).2.2.2 k hk |>.trans_eq (hScale dS)⟩
      exact (hCoordinate b (stat i j) (fun t => hCs t i j) (Cjet i j) hJets w hw).mono fun _ ht x =>
        (ht x).trans ((hBoundS hP hB hBP).trans hPowS)
  have hMat (i : Fin 3) (j : Bool × Fin 3) : good (mat i j) := by
    refine ⟨hMs i j,hMm i j,sM i j,hsM i j,fun l hl => hMcap i j l (by omega),?_⟩
    intro w hw
    have hJets : ∀ᵐ t ∂timeMeasure T,
        (∀ l, l.length ≤ b+2 → (Mjet i j t l : Space → ℂ) =ᵐ[volume]
          orderedDerivative l (mat i j t)) ∧
        ∀ k ≤ b+2, spatialWordMaximum (Mjet i j t) k ≤ H dM :=
      (hMjet i j).mono fun _ ht => ⟨ht.1,fun k hk => (ht.2.2.2 k hk).trans_eq (hScale dM)⟩
    exact (hCoordinate b (mat i j) (fun t => (hMs i j t).1) (Mjet i j) hJets w hw).mono fun _ ht x =>
      (ht x).trans ((hBoundM hP hB hBP).trans hPowM)
  have hGrad (i : Fin 3) : good (fun _ x => (conjugatingLogGradient a R x i:ℂ)) := by
    refine ⟨fun t => ⟨(hGs t i).1,((hGs t i).2 [] (by simp)).2⟩,
      hGm i,fun l => max 0 (sG i l),fun _ => le_max_left _ _,
      fun l _ t x => (hGcap t i l x).trans (le_max_right _ _),?_⟩
    intro w hw
    have hInv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have hWord := hGword i b w hw
    rw [max_eq_left hInv,one_pow,mul_one] at hWord
    have hConst : sG i (w.map axis) ≤ L := hWord.trans (mul_le_mul_of_nonneg_right ha (by positivity))
    exact Eventually.of_forall fun t x => (hGcap t i (w.map axis) x).trans
      (hConst.trans (hBoundG.le.trans ((pow_le_pow_left₀ zero_le_two hP kG).trans hPowG)))
  refine ⟨hBessel,?_⟩
  intro i j
  rcases j with ⟨flag,j⟩ | flag
  · cases flag
    · change good (fun t x => (raw i (true,j) (projIcc 0 T hT.le t,x):ℂ))
      simpa only [stat,raw,jacobiBesselValueCoefficient_clampTime,Function.comp_apply,clampTime] using hStat i j
    · exact hMat i (true,j)
  · cases flag
    · exact hMat i (false,0)
    · exact hGrad i

end ChaplyginBlowup.Acoustic
