import ChaplyginBlowup.AcousticFinitePredecessorScalarEstimateC2
import ChaplyginBlowup.AcousticFinitePredecessorBesselInputs
import ChaplyginBlowup.AcousticPredecessorBesselInputs
import ChaplyginBlowup.AcousticPredecessorScalarEstimate

/-! The scalar and vector inputs of the regular Jacobi forcing are
read from the same preceding solution and the original weighted source. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 23500000 in
theorem AcousticDriveSolution.exists_finitePredecessorJacobiInputsC2
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ dFixed dTop : ℕ,
    ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 → Real.sqrt T ≤ P^a₀ →
    ∀ {n : ℕ}, b ≤ n → ∀ {c f f' : SpaceTime → ℝ} {v J u F : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    let I := Icc (0:ℝ) T
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    (∀ t : I, ∀ x, c (t,x) ∈ Icc P⁻¹ P) → ContDiffOn ℝ 2 c O →
    ContinuousOn v O → ContinuousOn γ O →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x : Space => γ (t,x))) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    (3:ℝ)^(b+2)*H (b+2) ≤ P^a₀ →
    ∀ (U : List Space → Trace T SpatialL2) (W : List Space → Trace T EnergySpace)
      (J₀ : List Space → TimeL2 T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => W l t)) →
    HasTimeL2SpatialWeakDerivativesTo (n+1) J₀ →
    let τ := timeMeasure T
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U []) t x = u (t,x)) →
    (∀ t : I, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, J₀ [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let N (j : ℕ) := ‖coupledSobolevTraceSize j U W‖
    let S (j : ℕ) := weightedInverseSourceSobolevNorm J₀ j
    N b ≤ P^a₀*S b →
    ∀ (Z₀ P₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2)
      (F₀ : Fin 3 → TimeL2 T L²c) (B r : TimeL2 T L²c),
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (t,x) i : ℂ)
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let bsource (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫_ℝ
    let L := complexifySpatialL2.compLpL 2 τ
    ∀ (hV : ∀ t i, MemLp (Sobolev.partialCoeff (axis i) (V t i)) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Z₀ t x = c (t,x)*p (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, P₀ t x = c (t,x)^3*p (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Q₀ i t x = q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, F₀ i t x = ((conjugatingWeight a R x • F (t,x)) i:ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, B t x = (bsource (t,x):ℂ)) →
    (∀ᵐ t ∂τ, r t = B t-∑ i, Sobolev.scalarCoefficientL2 (hV t i) (L Z₀ t)) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    let rhs := S (n+1)+N n+H (n+1)*S b
    let growth (k : ℕ) := P^(k*(n+2))*Real.exp ((k:ℝ)*((n:ℝ)+2)^orderPower)
    ∃ (Z M R₁ : List Space → TimeL2 T L²c) (Q F₁ : Fin 3 → List Space → TimeL2 T L²c),
      Z [] = L Z₀ ∧ M [] = L P₀ ∧ R₁ [] = r ∧ (∀ i, Q i [] = L (Q₀ i)) ∧ (∀ i, F₁ i [] = F₀ i) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n M ∧
      HasTimeL2SpatialWeakDerivativesTo n R₁ ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F₁ i)) ∧
      (∀ i k (l : List (Fin 3)), l.length ≤ k → ‖F₁ i (l.map axis)‖ ≤ S k) ∧
      (∀ (l : List (Fin 3)), l.length ≤ b →
        ‖Z (l.map axis)‖ ≤ P^dFixed*S b ∧ ‖M (l.map axis)‖ ≤ P^dFixed*S b ∧
        ‖R₁ (l.map axis)‖ ≤ P^dFixed*S b ∧ ∀ i, ‖Q i (l.map axis)‖ ≤ P^dFixed*S b) ∧
      (∀ (l : List (Fin 3)), l.length ≤ n →
        ‖Z (l.map axis)‖ ≤ growth dTop*rhs ∧ ‖M (l.map axis)‖ ≤ growth dTop*rhs ∧
        ‖R₁ (l.map axis)‖ ≤ growth dTop*rhs ∧ ∀ i, ‖Q i (l.map axis)‖ ≤ growth dTop*rhs) ∧
      ∃ V : (Bool × Fin 3) → List Space → Trace T L²c,
        (∀ j t, HasSpatialWeakDerivativesTo n (fun l => V j l t)) ∧
        (∀ j, V j [] (leftEndpoint hT.le) = 0) ∧
        (∀ j, ∀ᵐ t ∂τ, traceExtension hT.le (V (true,j) []) t = L Z₀ t) ∧
        (∀ j, ∀ᵐ t ∂τ, traceExtension hT.le (V (false,j) []) t = L (Q₀ j) t) ∧
        (∀ j t k, k ≤ b → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ P^dFixed*S b) ∧
        ∀ j t k, k ≤ n → Real.sqrt T * spatialWordMaximum (fun l => V j l t) k ≤ growth dTop*rhs := by
  obtain ⟨d₀,d₁,hBessel⟩ := AcousticDriveSolution.exists_finitePredecessorBesselInput_timeSobolev_of_slices basis b a₀ (by omega) orderPower hOrderPower
  let k := d₀+d₁+a₀+a₀
  obtain ⟨r₀,r₁,hScalar⟩ := AcousticDriveSolution.exists_finiteMaterialMassResidual_physical_timeJetsC2 b k hb orderPower hOrderPower
  refine ⟨k+r₀,k+r₁,?_⟩
  intro T P a R hT hP hR ha hTime n hbn c f f' v J u F Y I O γ hRange hcJoint hvJoint hγJoint hc hv hγ G Γ E hG hΓ hG₀ hΓ₀
    H hBg U W J₀ hU hW hJ τ hU₀ hW₀ hJ₀ N S hBase Z₀ P₀ Q₀ F₀ B r V p q e d bsource L hV
    hZ₀ hP₀ hQ₀ hF₀ hB₀ hr he hd hEq rhs growth
  obtain ⟨Z,M,Q,hZbase,hMbase,hQbase,hZ,hM,hQ,hZrep,_,hQrep,hLow,hHigh,Wval,hWval,hWval₀,hWz,hWq,hWL,hWH⟩ :=
    hBessel hT hP hTime hbn Y hc hRange hv hγ G Γ E
      (fun t l e hl => hG t l e (by omega)) (fun t l e hl => hΓ t l e (by omega))
      hG₀ hΓ₀ hBg U W hW hW₀ Z₀ P₀ Q₀ hZ₀ hP₀ hQ₀
  obtain ⟨Uc,hUc,hUrep,hUbound⟩ := exists_predecessorVelocity_timeJets hT.le u U hU hU₀
  obtain ⟨Fs,Fv,hFs,hFv,hFsrep,hFvrep,hFbound⟩ := exists_weightedInverseBesselForcing_timeJets f F J₀ hJ hJ₀
  have hFbase (i : Fin 3) : Fv i [] = F₀ i := by
    apply Lp.ext
    filter_upwards [hFvrep i,hF₀ i] with t h h'
    apply Lp.ext
    filter_upwards [h,h'] with x hx hx'
    exact hx.trans hx'.symm
  have hP₁ := one_le_two.trans hP
  have hN (j : ℕ) : 0 ≤ N j := norm_nonneg _
  have hS (j : ℕ) : 0 ≤ S j := weightedInverseSourceSobolevNorm_nonneg _ _
  have hH (j : ℕ) : 0 ≤ H j := by dsimp only [H,weightedInverseBackgroundSobolevNorm]; positivity
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (hS _) (hN _)) (mul_nonneg (hH _) (hS _))
  have hHm : Monotone H := weightedInverseBackgroundSobolevNorm_monotone G Γ E
  have hPmono {i j : ℕ} (hh : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP₁ hh
  have hBgK : (3:ℝ)^(b+2)*H (b+1) ≤ P^k :=
    ((mul_le_mul_of_nonneg_left (hHm (Nat.le_succ _)) (by positivity)).trans hBg).trans
      (hPmono (by dsimp only [k]; omega))
  have hFixed : P^d₀*N b ≤ P^k*S b := calc
    _ ≤ P^d₀*(P^a₀*S b) := mul_le_mul_of_nonneg_left hBase (by positivity)
    _ = P^(d₀+a₀)*S b := by rw [pow_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hPmono (by dsimp only [k]; omega)) (hS b)
  have hNtop : N n ≤ rhs := (le_add_of_nonneg_left (hS _)).trans
    (le_add_of_nonneg_right (mul_nonneg (hH _) (hS _)))
  have hStop : S (n+1) ≤ rhs := (le_add_of_nonneg_right (hN _)).trans
    (le_add_of_nonneg_right (mul_nonneg (hH _) (hS _)))
  have hGrowthMono {i j : ℕ} (hh : i ≤ j) : growth i ≤ growth j := by
    dsimp only [growth]
    exact mul_le_mul (hPmono (Nat.mul_le_mul_right _ hh)) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))) (Real.exp_pos _).le (by positivity)
  have hGrowth (i : ℕ) (hi : i ≤ k) : P^i ≤ growth k :=
    (hPmono (hi.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ n+2 by omega)))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hAco : N n+H n*N b ≤ P^a₀*rhs := by
    calc
      _ ≤ N n+H (n+1)*(P^a₀*S b) := add_le_add le_rfl
        (mul_le_mul (hHm (Nat.le_succ _)) hBase (hN _) (hH _))
      _ = N n+P^a₀*(H (n+1)*S b) := by ring
      _ ≤ P^a₀*(S (n+1)+N n)+P^a₀*(H (n+1)*S b) := add_le_add
        ((le_add_of_nonneg_left (hS (n+1))).trans
          (le_mul_of_one_le_left (add_nonneg (hS _) (hN _)) (one_le_pow₀ hP₁))) le_rfl
      _ = _ := by dsimp only [rhs]; ring
  have hBesselFactor : P^(d₁*(n+1))*Real.exp ((d₁:ℝ)*((n:ℝ)+1)^orderPower)*(N n+H n*N b) ≤ growth k*rhs := by
    have hPow : d₁*(n+1)+a₀ ≤ k*(n+2) := calc
      _ ≤ d₁*(n+2)+a₀*(n+2) := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a₀ (show 1 ≤ n+2 by omega))
      _ = (d₁+a₀)*(n+2) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [k]; omega)
    have hExp : Real.exp ((d₁:ℝ)*((n:ℝ)+1)^orderPower) ≤ Real.exp ((k:ℝ)*((n:ℝ)+2)^orderPower) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (by exact_mod_cast (show d₁ ≤ k by dsimp only [k]; omega))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    calc
      _ ≤ P^(d₁*(n+1))*Real.exp ((d₁:ℝ)*((n:ℝ)+1)^orderPower)*(P^a₀*rhs) := mul_le_mul_of_nonneg_left hAco (by positivity)
      _ = P^(d₁*(n+1)+a₀)*Real.exp ((d₁:ℝ)*((n:ℝ)+1)^orderPower)*rhs := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hPmono hPow) hExp (Real.exp_pos _).le (by positivity)) hRhs
  have hLowest (l : List (Fin 3)) (hl : l.length ≤ b) :
      ‖Fs (l.map axis)‖ ≤ P^k*S b ∧ ‖Z (l.map axis)‖ ≤ P^k*S b ∧
      ∀ i, ‖Q i (l.map axis)‖ ≤ P^k*S b ∧ ‖Uc i (l.map axis)‖ ≤ P^k*S b := by
    have hUc' (i : Fin 3) : ‖Uc i (l.map axis)‖ ≤ P^k*S b := calc
      _ ≤ Real.sqrt T*‖spatialSobolevTraceSize U b‖ := hUbound i b hbn l hl
      _ ≤ P^a₀*(P^a₀*S b) := mul_le_mul hTime ((norms_le_coupledSobolevTraceSize b U W).1.trans hBase)
        (norm_nonneg _) (by positivity)
      _ = P^(a₀+a₀)*S b := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPmono (by dsimp only [k]; omega)) (hS b)
    obtain ⟨hz,hm,hq⟩ := hLow l hl
    exact ⟨((hFbound b l hl).1).trans (le_mul_of_one_le_left (hS b) (one_le_pow₀ hP₁)),
      hz.trans hFixed,fun i => ⟨(hq i).trans hFixed,hUc' i⟩⟩
  have hHighest (l : List (Fin 3)) (hl : l.length ≤ n) :
      ‖Fs (l.map axis)‖ ≤ growth k*rhs ∧ ‖Z (l.map axis)‖ ≤ growth k*rhs ∧
      ∀ i, ‖Q i (l.map axis)‖ ≤ growth k*rhs ∧ ‖Uc i (l.map axis)‖ ≤ growth k*rhs := by
    have hPtop : P^a₀ ≤ growth k := hGrowth a₀ (by dsimp only [k]; omega)
    have hUc' (i : Fin 3) : ‖Uc i (l.map axis)‖ ≤ growth k*rhs := by
      refine (hUbound i n le_rfl l hl).trans (mul_le_mul (hTime.trans hPtop) ?_ (norm_nonneg _) (by positivity))
      exact (norms_le_coupledSobolevTraceSize n U W).1.trans hNtop
    obtain ⟨hz,hm,hq⟩ := hHigh l hl
    exact ⟨((hFbound (n+1) l (hl.trans (Nat.le_succ _))).1.trans hStop).trans
      (le_mul_of_one_le_left hRhs ((one_le_pow₀ hP₁).trans hPtop)),
      hz.trans hBesselFactor,fun i => ⟨(hq i).trans hBesselFactor,hUc' i⟩⟩
  have hr' : ∀ᵐ t ∂τ, r t = B t-∑ i, Sobolev.scalarCoefficientL2 (hV t i) (Z [] t) := by
    rw [hZbase]
    exact hr
  obtain ⟨R₁,hRbase,hRder,hRlow,hRhigh⟩ := hScalar hT hP hR ha hbn Y hRange
    hcJoint hvJoint hγJoint hc hv hγ G Γ E
    (fun t l e hl => hG t l e (lt_of_lt_of_le hl (le_max_left _ _))) (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (le_max_left _ _)))
    hG₀ hΓ₀ hBgK
    Fs Z Q Uc B r (hFs.mono (Nat.le_succ _)) hZ hQ hUc hV hFsrep hZrep hQrep hUrep hB₀ hr' he hd hEq
    (hS b) (hS (n+1)) (hN n) hLowest hHighest
  refine ⟨Z,M,R₁,Q,Fv,hZbase,hMbase,hRbase,hQbase,hFbase,hZ,hM,hRder,hQ,hFv,?_,?_,?_,?_⟩
  · exact fun i k l hl => (hFbound k l hl).2 i
  · intro l hl
    have cap {z : ℝ} {e : ℕ} (he : e ≤ k+r₀) (hz : z ≤ P^e*S b) : z ≤ P^(k+r₀)*S b :=
      hz.trans (mul_le_mul_of_nonneg_right (hPmono he) (hS _))
    obtain ⟨hz,hm,hq⟩ := hLow l hl
    exact ⟨cap (by omega) (hz.trans hFixed),cap (by omega) (hm.trans hFixed),cap (by omega) (hRlow l hl),
      fun i => cap (by omega) ((hq i).trans hFixed)⟩
  · intro l hl
    have cap {z : ℝ} {d : ℕ} (hd : d ≤ k+r₁) (hz : z ≤ growth d*rhs) : z ≤ growth (k+r₁)*rhs :=
      hz.trans (mul_le_mul_of_nonneg_right (hGrowthMono hd) hRhs)
    obtain ⟨hz,hm,hq⟩ := hHigh l hl
    exact ⟨cap (by omega) (hz.trans hBesselFactor),cap (by omega) (hm.trans hBesselFactor),
      cap (by omega) (hRhigh l hl),fun i => cap (by omega) ((hq i).trans hBesselFactor)⟩

  · refine ⟨Wval,hWval,hWval₀,hWz,hWq,?_,?_⟩
    · exact fun j t l hl => ((hWL j t l hl).trans hFixed).trans
        (mul_le_mul_of_nonneg_right (hPmono (by omega)) (hS _))
    · exact fun j t l hl => ((hWH j t l hl).trans hBesselFactor).trans
        (mul_le_mul_of_nonneg_right (hGrowthMono (by omega)) hRhs)

end ChaplyginBlowup.Acoustic
