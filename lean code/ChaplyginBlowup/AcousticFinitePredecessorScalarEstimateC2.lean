import ChaplyginBlowup.AcousticFinitePredecessorScalarRemainderC1
import ChaplyginBlowup.AcousticFiniteMaterialMassCoefficientBackgroundC2
import ChaplyginBlowup.AcousticMassRawLeibniz

/-! Derive both estimates on the scalar material remainder from the
same acoustic equation. At the fixed order all coefficient and field
bounds are taken at the fixed order, independently of the top order. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal Distributions InnerProductSpace RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 26000000 in
theorem AcousticDriveSolution.exists_finiteMaterialMassResidual_physical_timeJetsC2 (b a₀ : ℕ) (hb : 5 ≤ b)
    (orderPower : ℕ := 4) (hOrderPower : 3 ≤ orderPower := by decide) :
    ∃ dFixed dTop : ℕ,
    ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f f' : SpaceTime → ℝ} {v J u : SpaceTime → Space}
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
    (∀ t, HasSpatialWeakDerivativesTo (n+3) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+2) (fun l => Γ l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    let H (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    (3:ℝ)^(b+2)*H (b+1) ≤ P^a₀ →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c)
      (B r : TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    let τ := timeMeasure T
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (t,x) i:ℂ)
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let bsource (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫_ℝ
    ∀ (hV : ∀ t i, MemLp (Sobolev.partialCoeff (axis i) (V t i)) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Z [] t x = (c (t,x)*p (t,x):ℝ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, U i [] t x = (u (t,x) i:ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, B t x = (bsource (t,x):ℂ)) →
    (∀ᵐ t ∂τ, r t = B t-∑ i, Sobolev.scalarCoefficientL2 (hV t i) (Z [] t)) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    ∀ {base fTop prev : ℝ}, 0 ≤ base → 0 ≤ fTop → 0 ≤ prev →
    let rhs := fTop+prev+H (n+1)*base
    let growth (d k : ℕ) := P^(d*(k+2))*Real.exp ((d:ℝ)*((k:ℝ)+2)^orderPower)
    (∀ (I : List (Fin 3)), I.length ≤ b → ‖F (I.map axis)‖ ≤ P^a₀*base ∧ ‖Z (I.map axis)‖ ≤ P^a₀*base ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ P^a₀*base ∧ ‖U i (I.map axis)‖ ≤ P^a₀*base) →
    (∀ (I : List (Fin 3)), I.length ≤ n → ‖F (I.map axis)‖ ≤ growth a₀ n*rhs ∧
      ‖Z (I.map axis)‖ ≤ growth a₀ n*rhs ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ growth a₀ n*rhs ∧ ‖U i (I.map axis)‖ ≤ growth a₀ n*rhs) →
    ∃ S : List Space → TimeL2 T L²c,
      S [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n S ∧
      (∀ (I : List (Fin 3)), I.length ≤ b → ‖S (I.map axis)‖ ≤ P^dFixed*base) ∧
      ∀ (I : List (Fin 3)), I.length ≤ n → ‖S (I.map axis)‖ ≤ growth dTop n*rhs := by
  obtain ⟨C,hC,hScalar⟩ := AcousticDriveSolution.exists_finiteMaterialMassResidual_timeJets_from_predecessorC1
  obtain ⟨d₀,d₁,hCoeff⟩ := exists_finiteMaterialMassCoefficient_jets_of_backgroundC2 b a₀ (by omega) orderPower hOrderPower
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  let exponent := a₀+d₀+d₁+k+3
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (Real.exp (((exponent*7:ℕ):ℝ)*((b:ℝ)+2)^orderPower))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨(exponent*7)*(b+2)+l+(a₀+1),exponent*7,?_⟩
  intro T P a R hT hP hR ha n hbn c f f' v J u Y I O γ hRange hcJoint hvJoint hγJoint hc hv hγ G Γ E hG hΓ hG₀ hΓ₀ H hBase
    F Z Q U B r hF hZ hQ hU τ V p q e d bsource hV hF₀ hZ₀ hQ₀ hU₀ hB₀ hr he hd hEq
    base fTop prev hbase hfTop hprev rhs growth hFieldLow hFieldHigh
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hH₁ (j : ℕ) : 1 ≤ H j := by
    dsimp only [H,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (j+2)),norm_nonneg (spatialSobolevTraceSize Γ (j+1)),
      norm_nonneg (spatialSobolevTraceSize E j)]
  have hH (j : ℕ) : 0 ≤ H j := zero_le_one.trans (hH₁ j)
  have hcne (z : SpaceTime) (hz : z ∈ O) : c z ≠ 0 :=
    ((inv_pos.mpr hPpos).trans_le (hRange ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).1).ne'
  have hvDiff (t : ℝ) (ht : t ∈ Ioo 0 T) : Differentiable ℝ (fun x : Space => v (t,x)) :=
    (hv ⟨t,Ioo_subset_Icc_self ht⟩).differentiable (by simp)

  let z (j : ℕ) := P^(j+2)*Real.exp (((j:ℝ)+2)^orderPower)
  let X (j : ℕ) := z j^exponent
  have hPower (j k : ℕ) : z j^k = growth k j := by
    dsimp only [z,growth]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (j+2) k]
  have hz (j : ℕ) : P^(j+2) ≤ z j := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hzP (j : ℕ) : P ≤ z j := by
    have h := pow_le_pow_right₀ hP₁ (show 1 ≤ j+2 by omega)
    exact (by simpa only [pow_one] using h : P ≤ P^(j+2)).trans (hz j)
  have hz₁ (j : ℕ) : 1 ≤ z j := hP₁.trans (hzP j)
  have hX (j : ℕ) : 0 ≤ X j := pow_nonneg (zero_le_one.trans (hz₁ j)) _
  have hConst (j : ℕ) {k : ℕ} (hk : k ≤ exponent) : P^k ≤ X j :=
    (pow_le_pow_left₀ hP₀ (hzP j) k).trans (pow_le_pow_right₀ (hz₁ j) hk)
  have hGrowth (j : ℕ) {k : ℕ} (hk : k ≤ exponent) : growth k j ≤ X j := by
    rw [← hPower]
    exact pow_le_pow_right₀ (hz₁ j) hk
  have hXlarge (j : ℕ) : 3 ≤ X j := ((by norm_num : (3:ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ zero_le_two hP 2)).trans (hConst j (by dsimp only [exponent]; omega))
  have hCcap (j : ℕ) : C ≤ X j := hk.le.trans ((pow_le_pow_left₀ zero_le_two hP k).trans
    (hConst j (by dsimp only [exponent]; omega)))
  have hThree (j : ℕ) : (3:ℝ)^(j+2) ≤ X j := calc
    _ ≤ (P^2)^(j+2) := pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ = (P^(j+2))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 (j+2)]
    _ ≤ z j^2 := pow_le_pow_left₀ (by positivity) (hz j) 2
    _ ≤ _ := pow_le_pow_right₀ (hz₁ j) (by dsimp only [exponent]; omega)
  have hTwo (j : ℕ) : (2:ℝ)^j ≤ X j := ((pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) j).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega))).trans (hThree j)
  have hCall (j : ℕ) (hbj : b ≤ j) (hjn : j ≤ n) {result : ℝ} (hresult : 0 ≤ result)
      (hOff : H (j+1)*base ≤ result)
      (hFields : ∀ (I : List (Fin 3)), I.length ≤ j → ‖F (I.map axis)‖ ≤ X j*result ∧
        ‖Z (I.map axis)‖ ≤ X j*result ∧ ∀ i, ‖Q i (I.map axis)‖ ≤ X j*result ∧
          ‖U i (I.map axis)‖ ≤ X j*result) :
      ∃ S : List Space → TimeL2 T L²c, S [] = r ∧ HasTimeL2SpatialWeakDerivativesTo j S ∧
        ∀ (I : List (Fin 3)), I.length ≤ j → ‖S (I.map axis)‖ ≤ X j^7*result := by
    obtain ⟨hA,_,hAm,s,w,A,_,_,hLowCoefficients,hWeight,hWword,hWcap,hJets⟩ :=
      hCoeff hT hP hR ha hbj c γ v hRange hcJoint hvJoint hγJoint hc hv hγ G Γ E
        (fun t l e hl => hG t l e (lt_of_lt_of_le hl (Nat.add_le_add_right hjn 3)))
        (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (Nat.add_le_add_right hjn 2))) hG₀ hΓ₀ hBase
    have hLowCap : P^a₀*base ≤ X j*base :=
      mul_le_mul_of_nonneg_right (hConst j (by dsimp only [exponent]; omega)) hbase
    have hLow (I : List (Fin 3)) (hI : I.length ≤ b) :
        ‖F (I.map axis)‖ ≤ X j*base ∧ ‖Z (I.map axis)‖ ≤ X j*base ∧ ∀ i, ‖Q i (I.map axis)‖ ≤ X j*base := by
      obtain ⟨h₁,h₂,h₃⟩ := hFieldLow I hI
      exact ⟨h₁.trans hLowCap,h₂.trans hLowCap,fun i => (h₃ i).1.trans hLowCap⟩
    have hCoeffCap : growth d₁ j ≤ X j := hGrowth j (by dsimp only [exponent]; omega)
    exact hScalar (hT := hT) hb hbj Y (hcJoint.of_le (by norm_num)) hcne hvDiff F Z Q U B r (hF.mono hjn) (hZ.mono hjn)
      (fun i => (hQ i).mono hjn) (fun i => (hU i).mono hjn) hV hF₀ hZ₀ hQ₀ hU₀ hB₀ hr he hd hEq
      hA hLowCoefficients hWeight (fun _ => w) hWword hAm A
      (A₀ := P^d₀) (A₁ := growth d₁ j*H (j+1)) (W₁ := growth d₁ j)
      (X := X j) (off := H (j+1)) (base := base) (rhs := result)
      (pow_pos hPpos _) (mul_nonneg (by dsimp only [growth]; positivity) (hH _)) (by dsimp only [growth]; positivity)
      (hXlarge j) (hCcap j) (hH _) hbase hresult hOff (hTwo j) (hThree j)
      (hConst j (by dsimp only [exponent]; omega)) (mul_le_mul_of_nonneg_right hCoeffCap (hH _)) hCoeffCap
      hJets (fun _ => hWcap) hLow hFields
  let low := H (b+1)*base+base
  have hlow : 0 ≤ low := add_nonneg (mul_nonneg (hH _) hbase) hbase
  have hBaseLow : base ≤ low := le_add_of_nonneg_left (mul_nonneg (hH _) hbase)
  have hFieldFixed (l : List (Fin 3)) (hL : l.length ≤ b) :
      ‖F (l.map axis)‖ ≤ X b*low ∧ ‖Z (l.map axis)‖ ≤ X b*low ∧
      ∀ i, ‖Q i (l.map axis)‖ ≤ X b*low ∧ ‖U i (l.map axis)‖ ≤ X b*low := by
    have cap : P^a₀*base ≤ X b*low := mul_le_mul (hConst b (by dsimp only [exponent]; omega)) hBaseLow hbase (hX b)
    obtain ⟨hF',hZ',hU'⟩ := hFieldLow l hL
    exact ⟨hF'.trans cap,hZ'.trans cap,fun i => ⟨(hU' i).1.trans cap,(hU' i).2.trans cap⟩⟩
  have hHfixed : H (b+1) ≤ P^a₀ :=
    (le_mul_of_one_le_left (hH _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hBase
  have hFixedFactor : low ≤ P^(a₀+1)*base := calc
    _ ≤ P^a₀*base+P^a₀*base := add_le_add (mul_le_mul_of_nonneg_right hHfixed hbase)
      (le_mul_of_one_le_left hbase (one_le_pow₀ hP₁))
    _ = 2*(P^a₀*base) := by ring
    _ ≤ P*(P^a₀*base) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hFixedSize : X b^7*low ≤ P^((exponent*7)*(b+2)+l+(a₀+1))*base := calc
    _ ≤ X b^7*(P^(a₀+1)*base) := mul_le_mul_of_nonneg_left hFixedFactor (by positivity)
    _ = growth (exponent*7) b*(P^(a₀+1)*base) := by dsimp only [X]; rw [← pow_mul,hPower]
    _ ≤ (P^((exponent*7)*(b+2))*P^l)*(P^(a₀+1)*base) := by
      dsimp only [growth]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hl.le.trans (pow_le_pow_left₀ zero_le_two hP _)) (by positivity)) (by positivity)
    _ = _ := by simp only [pow_add]; ring
  obtain ⟨S₀,hS₀,hS₀der,hS₀bound⟩ := hCall b le_rfl hbn hlow (le_add_of_nonneg_right hbase) hFieldFixed
  have hrhs : 0 ≤ rhs := add_nonneg (add_nonneg hfTop hprev) (mul_nonneg (hH _) hbase)
  have hFieldTop (l : List (Fin 3)) (hL : l.length ≤ n) :
      ‖F (l.map axis)‖ ≤ X n*rhs ∧ ‖Z (l.map axis)‖ ≤ X n*rhs ∧
      ∀ i, ‖Q i (l.map axis)‖ ≤ X n*rhs ∧ ‖U i (l.map axis)‖ ≤ X n*rhs := by
    have cap := mul_le_mul_of_nonneg_right (hGrowth n (by dsimp only [exponent]; omega : a₀ ≤ exponent)) hrhs
    obtain ⟨hF',hZ',hU'⟩ := hFieldHigh l hL
    exact ⟨hF'.trans cap,hZ'.trans cap,fun i => ⟨(hU' i).1.trans cap,(hU' i).2.trans cap⟩⟩
  obtain ⟨S,hS₀',hS,hSbound⟩ := hCall n hbn le_rfl hrhs (le_add_of_nonneg_left (add_nonneg hfTop hprev)) hFieldTop
  refine ⟨S,hS₀',hS,?_,?_⟩
  · intro l hl
    have hLen : (l.map axis).length ≤ b := by simpa only [List.length_map] using hl
    rw [hS.eq_of_base hS₀der (hS₀'.trans hS₀.symm) _ (hLen.trans hbn) hLen]
    exact (hS₀bound l hl).trans hFixedSize
  · intro l hl
    refine (hSbound l hl).trans_eq ?_
    dsimp only [X]
    rw [← pow_mul,hPower]

end ChaplyginBlowup.Acoustic
