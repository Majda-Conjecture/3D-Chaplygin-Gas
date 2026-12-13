import ChaplyginBlowup.FiniteJacobiRegularFromPredecessor
import ChaplyginBlowup.AcousticJacobiRegularSobolev
import ChaplyginBlowup.FiniteMaterialMomentumRemainder

/-! The spatial regularity of the actual ordinary source in the Jacobi
equation. The differentiated momentum input is supplied by the pressure
of the predecessor. The fixed-order estimate uses only fixed-order data,
and is transferred to the same vector used in the high-order bound. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 10000000 in
private theorem jacobiRegular_order_cost_le {b n : ℕ} (hbn : b ≤ n)
    {X off f d : ℝ} (hX : 12 ≤ X) (hoff : 0 ≤ off) (hf : 0 ≤ f) (hd : 0 ≤ d) (hfd : off*f ≤ d)
    (hP₂ : (2:ℝ)^(n+1) ≤ X) (hP₃ : (3:ℝ)^(n+3) ≤ X)
    {C K Km A₀ A₁ D₀ D₁ Dg g₀ g₁ U₀ U₁ R₀ R₁ F₁ conversion : ℝ}
    (hC : C ∈ Icc 0 X) (hK : K ∈ Icc 0 X) (hKm : Km ∈ Icc 0 X)
    (hA₀ : A₀ ∈ Icc 0 X) (hA₁ : A₁ ∈ Icc 0 (X*off))
    (hD₀ : D₀ ∈ Icc 0 X) (hD₁ : D₁ ∈ Icc 0 (X*off)) (hDg : Dg ∈ Icc 0 X)
    (hg₀ : g₀ ∈ Icc 0 (X*f)) (hg₁ : g₁ ∈ Icc 0 (X*d))
    (hU₀ : U₀ ∈ Icc 0 (X*f)) (hU₁ : U₁ ∈ Icc 0 (X*d))
    (hR₀ : R₀ ∈ Icc 0 (X*f)) (hR₁ : R₁ ∈ Icc 0 (X*d))
    (hF₁ : F₁ ∈ Icc 0 (X*d)) (hConversion : conversion ∈ Icc 0 X) :
    let Q₀ := (3:ℝ)^(b+1)*U₀
    let Q₁ := (3:ℝ)^(n+1)*U₁
    let M₀ := R₀+U₀+g₀+(2:ℝ)^b*Km*(2*A₀*Q₀)
    let M₁ := R₁+U₁+g₁+(2:ℝ)^n*Km*(A₁*Q₀+A₀*Q₁)
    let R (k : ℕ) := C*(2:ℝ)^(k+1)*(3:ℝ)^(k+3)
    let L₀ := 12*M₀+R b*(2*A₀*U₀)
    let L₁ := 12*M₁+R n*(A₁*U₀+A₀*U₁)
    let N₀ := (3:ℝ)^(b+1)*(L₀+9*U₀)
    let N₁ := (3:ℝ)^(n+2)*(L₁+9*U₁)
    let L := F₁+(2:ℝ)^(n+1)*K*(D₁*N₀+D₀*N₁)+((2:ℝ)^(n+1)*(3:ℝ)^(n+2))*(Dg*L₁)
    (2:ℝ)^(n+1)*(conversion*L) ≤ X^19*d := by
  intro Q₀ Q₁ M₀ M₁ R L₀ L₁ N₀ N₁ L
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12).trans hX
  have hX₀ : 0 ≤ X := zero_le_one.trans hX₁
  have hX₂ : 2 ≤ X := (by norm_num : (2:ℝ) ≤ 12).trans hX
  have htwo (k : ℕ) (hk : k ≤ n+1) : (2:ℝ)^k ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans hP₂
  have hthree (k : ℕ) (hk : k ≤ n+3) : (3:ℝ)^k ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans hP₃
  have hMul {a u s : ℝ} {i j : ℕ} (ha : a ≤ X^i) (hu : u ≤ X^j*s) (hu₀ : 0 ≤ u) :
      a*u ≤ X^(i+j)*s := by
    rw [pow_add,mul_assoc]
    exact mul_le_mul ha hu hu₀ (pow_nonneg hX₀ _)
  have hMul₁ {a u s : ℝ} {j : ℕ} (ha : a ≤ X) (hu : u ≤ X^j*s) (hu₀ : 0 ≤ u) :
      a*u ≤ X^(j+1)*s := by
    simpa only [pow_one,Nat.add_comm 1 j] using hMul (i := 1) (by simpa only [pow_one] using ha) hu hu₀
  have hLift {u s : ℝ} {i j : ℕ} (hs : 0 ≤ s) (hij : i ≤ j) (hu : u ≤ X^i*s) : u ≤ X^j*s :=
    hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX₁ hij) hs)
  have hSum {u v s : ℝ} {j : ℕ} (hs : 0 ≤ s) (hu : u ≤ X^j*s) (hv : v ≤ X^j*s) :
      u+v ≤ X^(j+1)*s := by
    calc
      _ ≤ X^j*s+X^j*s := add_le_add hu hv
      _ = 2*(X^j*s) := by ring
      _ ≤ X*(X^j*s) := mul_le_mul_of_nonneg_right hX₂ (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hThreeTerms {x y z s : ℝ} (hs : 0 ≤ s) (hx : x ≤ X*s) (hy : y ≤ X*s) (hz : z ≤ X*s) :
      x+y+z ≤ X^2*s := by
    calc
      _ ≤ X*s+X*s+X*s := add_le_add (add_le_add hx hy) hz
      _ = 3*(X*s) := by ring
      _ ≤ X*(X*s) := mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 12).trans hX) (by positivity)
      _ = _ := by ring
  have hCross {a u : ℝ} {j : ℕ} (ha : a ≤ X*off) (hu : u ≤ X^j*f) (hu₀ : 0 ≤ u) :
      a*u ≤ X^(j+1)*d := by
    calc
      _ ≤ (X*off)*(X^j*f) := mul_le_mul ha hu hu₀ (by positivity)
      _ = X^(j+1)*(off*f) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfd (pow_nonneg hX₀ _)
  have hA₀pos := hA₀.1
  have hA₁pos := hA₁.1
  have hD₀pos := hD₀.1
  have hD₁pos := hD₁.1
  have hDgpos := hDg.1
  have hKpos := hK.1
  have hKmpos := hKm.1
  have hCpos := hC.1
  have hU₀pos := hU₀.1
  have hU₁pos := hU₁.1
  have hR₀pos := hR₀.1
  have hR₁pos := hR₁.1
  have hg₀pos := hg₀.1
  have hg₁pos := hg₁.1
  have hFpos := hF₁.1
  have hU₀' : U₀ ≤ X^1*f := by simpa only [pow_one] using hU₀.2
  have hU₁' : U₁ ≤ X^1*d := by simpa only [pow_one] using hU₁.2
  have hQ₀pos : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ₁pos : 0 ≤ Q₁ := by dsimp only [Q₁]; positivity
  have hQ₀ : Q₀ ≤ X^2*f := hMul₁ (hthree (b+1) (by omega)) hU₀' hU₀pos
  have hQ₁ : Q₁ ≤ X^2*d := hMul₁ (hthree (n+1) (by omega)) hU₁' hU₁pos
  have hKm₂ (k : ℕ) (hk : k ≤ n+1) : (2:ℝ)^k*Km ≤ X^2 := by
    simpa only [pow_two] using mul_le_mul (htwo k hk) hKm.2 hKmpos hX₀
  have hLow : R₀+U₀+g₀ ≤ X^2*f := hThreeTerms hf hR₀.2 hU₀.2 hg₀.2
  have hHigh : R₁+U₁+g₁ ≤ X^2*d := hThreeTerms hd hR₁.2 hU₁.2 hg₁.2
  have hM₀ : M₀ ≤ X^7*f := by
    have hTwoA : 2*A₀ ≤ X^2 := by
      simpa only [pow_two] using mul_le_mul hX₂ hA₀.2 hA₀pos hX₀
    have hProd : 2*A₀*Q₀ ≤ X^4*f := hMul hTwoA hQ₀ hQ₀pos
    have hExtra : (2:ℝ)^b*Km*(2*A₀*Q₀) ≤ X^6*f :=
      hMul (hKm₂ b (by omega)) hProd (by positivity)
    exact hSum hf (hLift hf (by decide : 2 ≤ 6) hLow) hExtra
  have hM₁ : M₁ ≤ X^7*d := by
    have hProd : A₁*Q₀+A₀*Q₁ ≤ X^4*d :=
      hSum hd (hCross hA₁.2 hQ₀ hQ₀pos) (hMul₁ hA₀.2 hQ₁ hQ₁pos)
    have hExtra : (2:ℝ)^n*Km*(A₁*Q₀+A₀*Q₁) ≤ X^6*d :=
      hMul (hKm₂ n (Nat.le_succ n)) hProd (by positivity)
    exact hSum hd (hLift hd (by decide : 2 ≤ 6) hHigh) hExtra
  have hRcap (k : ℕ) (hk : k ≤ n) : R k ≤ X^3 := by
    dsimp only [R]
    calc
      _ ≤ X*X*X := mul_le_mul (mul_le_mul hC.2 (htwo (k+1) (by omega)) (by positivity) hX₀)
        (hthree (k+3) (by omega)) (by positivity) (by positivity)
      _ = _ := by ring
  have hM₀pos : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁pos : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hL₀ : L₀ ≤ X^9*f := by
    have hProd : 2*(A₀*U₀) ≤ X^3*f := hMul₁ hX₂ (hMul₁ hA₀.2 hU₀' hU₀pos) (by positivity)
    have hRem : R b*(2*A₀*U₀) ≤ X^6*f := by
      rw [show 2*A₀*U₀ = 2*(A₀*U₀) by ring]
      exact hMul (hRcap b hbn) hProd (by positivity)
    exact hSum hf (hMul₁ hX hM₀ hM₀pos) (hLift hf (by decide : 6 ≤ 8) hRem)
  have hL₁ : L₁ ≤ X^9*d := by
    have hProd : A₁*U₀+A₀*U₁ ≤ X^3*d :=
      hSum hd (hCross hA₁.2 hU₀' hU₀pos) (hMul₁ hA₀.2 hU₁' hU₁pos)
    have hRem : R n*(A₁*U₀+A₀*U₁) ≤ X^6*d := hMul (hRcap n le_rfl) hProd (by positivity)
    exact hSum hd (hMul₁ hX hM₁ hM₁pos) (hLift hd (by decide : 6 ≤ 8) hRem)
  have hL₀pos : 0 ≤ L₀ := by dsimp only [L₀,R]; positivity
  have hL₁pos : 0 ≤ L₁ := by dsimp only [L₁,R]; positivity
  have hNine : 9 ≤ X := (by norm_num : (9:ℝ) ≤ 12).trans hX
  have hN₀ : N₀ ≤ X^11*f := hMul₁ (hthree (b+1) (by omega))
    (hSum hf hL₀ (hLift hf (by decide : 2 ≤ 9) (hMul₁ hNine hU₀' hU₀pos))) (by positivity)
  have hN₁ : N₁ ≤ X^11*d := hMul₁ (hthree (n+2) (by omega))
    (hSum hd hL₁ (hLift hd (by decide : 2 ≤ 9) (hMul₁ hNine hU₁' hU₁pos))) (by positivity)
  have hN₀pos : 0 ≤ N₀ := by dsimp only [N₀]; positivity
  have hN₁pos : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  have hProd : D₁*N₀+D₀*N₁ ≤ X^13*d :=
    hSum hd (hCross hD₁.2 hN₀ hN₀pos) (hMul₁ hD₀.2 hN₁ hN₁pos)
  have hMain : (2:ℝ)^(n+1)*K*(D₁*N₀+D₀*N₁) ≤ X^15*d := by
    have h := mul_le_mul hP₂ hK.2 hKpos hX₀
    exact hMul (i := 2) (by simpa only [pow_two] using h) hProd (by positivity)
  have hWeight : ((2:ℝ)^(n+1)*(3:ℝ)^(n+2))*(Dg*L₁) ≤ X^12*d := by
    have h := mul_le_mul hP₂ (hthree (n+2) (by omega)) (by positivity) hX₀
    exact hMul (i := 2) (by simpa only [pow_two] using h) (hMul₁ hDg.2 hL₁ hL₁pos) (by positivity)
  have hL : L ≤ X^17*d := by
    have hF : F₁ ≤ X^1*d := by simpa only [pow_one] using hF₁.2
    exact hSum hd (hSum hd (hLift hd (by decide : 1 ≤ 15) hF) hMain)
      (hLift hd (by decide : 12 ≤ 16) hWeight)
  have hLpos : 0 ≤ L := by dsimp only [L]; positivity
  exact hMul₁ hP₂ (hMul₁ hConversion.2 hL hLpos) (mul_nonneg hConversion.1 hLpos)

set_option maxHeartbeats 28500000 in
theorem AcousticFinitePressureSpatialData.exists_jacobiRegular_realSobolev_at_order
    (a₀ : ℕ) (θ : ℕ → ℝ) (hθ : ∀ n, 0 ≤ θ n) :
    ∃ d : ℕ, ∀ {T κ P : ℝ} {b n target : ℕ}, 2 ≤ P → 5 ≤ b → b ≤ n → target ≤ n+1 →
    ∀ {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {hD : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {S : Variables ℝ} {Fvol : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ hD S Fvol),
    ∀ (J : Fin 3 → TimeL2 T ScalarL2),
    (∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S.q (t,x) i) =ᵐ[volume] J i t) →
    ∀ (v : ℝ → Fin 3 → Space → ℂ)
      (hv : ∀ t, Sobolev.BoundedBesselCoefficientWords (v t))
      (hvS : ∀ j, ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (v t j)),
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ j (l : List Space), l.length ≤ n → MemLp (fun z : SpaceTime => orderedDerivative l (v z.1 j) z.2)
      ⊤ ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (A : Fin 3 → ℝ → List Space → L²c)
      (Z r p : List Space → TimeL2 T L²c) (Q F : Fin 3 → List Space → TimeL2 T L²c)
      (H : Fin 3 → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n Z → HasTimeL2SpatialWeakDerivativesTo n r →
    HasTimeL2SpatialWeakDerivativesTo n p →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (F i)) →
    let τ := timeMeasure T
    (∀ i, ∀ᵐ t ∂τ, H i t = (complexifySpatialL2.compLpL 2 τ (J i)) t-
      ∑ j, Sobolev.scalarCoefficientL2 (hv t j [i] (by simp)) (Q j [] t)) →
    ∀ {A₀ A₁ U₀ U₁ R₀ R₁ F₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 ≤ U₀ → 0 ≤ U₁ →
    0 ≤ R₀ → 0 ≤ R₁ → 0 ≤ F₁ →
    (∀ j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+2 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (n+2) (A j t) ∧
      (∀ k ≤ b+2, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ n+2, spatialWordMaximum (A j t) k ≤ A₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ b → ‖Z (I.map axis)‖ ≤ U₀ ∧ ‖Q i (I.map axis)‖ ≤ U₀) →
    (∀ i (I : List (Fin 3)), I.length ≤ n → ‖Z (I.map axis)‖ ≤ U₁ ∧ ‖Q i (I.map axis)‖ ≤ U₁) →
    (∀ (I : List (Fin 3)), I.length ≤ b → ‖r (I.map axis)‖ ≤ R₀ ∧ ‖p (I.map axis)‖ ≤ R₀) →
    (∀ (I : List (Fin 3)), I.length ≤ n → ‖r (I.map axis)‖ ≤ R₁ ∧ ‖p (I.map axis)‖ ≤ R₁) →
    (∀ i (I : List (Fin 3)), I.length ≤ target → ‖F i (I.map axis)‖ ≤ F₁) →
    ∀ (Cj DC : ℝ → Fin 3 → Fin 3 → Space → ℂ) (g Dg : ℝ → Fin 3 → Space → ℂ),
    ∀ (hCj : ∀ t i j, MemLp (Cj t i j) ⊤ (volume : Measure Space)),
    ∀ (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space)),
    ∀ (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space)),
    ∀ (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)),
    ∀ G : Fin 3 → TimeL2 T L²c,
    (∀ i, ∀ᵐ t ∂τ, G i t = Sobolev.finiteJacobiRegularSourceL2 (hv t) (hCj t) (hDC t) (hg t) (hDg t)
      (Z [] t) (r [] t) (p [] t) (fun j => Q j [] t) (fun j => F j [] t) (fun j => H j t) i) →
    let a (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => Cj t i k
      | .inl (true,k) => DC t i k
      | .inr _ => Dg t i
    (∀ i j, ∀ᵐ t ∂τ, ContDiff ℝ ∞ (a i j t)) → (∀ t i, ContDiff ℝ ∞ (g t i)) →
    (∀ i j (l : List Space), l.length ≤ n+1-2 →
      MemLp (fun z : SpaceTime => orderedDerivative l (a i j z.1) z.2) ⊤
        (τ.prod (volume : Measure Space))) →
    ∀ (Bg : Fin 3 → List Space → ℝ),
    (∀ t i l x, ‖orderedDerivative l (g t i) x‖ ≤ Bg i l) →
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a i j z.1) z.2)
      (τ.prod (volume : Measure Space))) →
    (∀ i l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (g z.1 i) z.2)
      (τ.prod (volume : Measure Space))) →
    ∀ (E : Fin 3 → ((Bool × Fin 3) ⊕ Unit) → ℝ → List Space → L²c) {D₀ D₁ Dg₁ : ℝ},
    0 < D₀ → 0 ≤ D₁ → 0 ≤ Dg₁ →
    (∀ i j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+1 →
        (E i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (a i j t)) ∧
      HasSpatialWeakDerivativesTo (n+1) (E i j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E i j t) k ≤ D₀) ∧
      (∀ k ≤ n+1, spatialWordMaximum (E i j t) k ≤ D₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ n+1 → Bg i (I.map axis) ≤ Dg₁) →
    ∀ {ρmass : SpaceTime → ℝ} {mass : ℝ}, 0 ≤ mass →
    slabVolume T ≤ ENNReal.ofReal mass • slabMassMeasure T ρmass →
    ∀ (G₀ : MassSlabL2 T ρmass) (S₀ : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S₀ i (t,x)) =ᵐ[volume] G i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S₀ i z).re = G₀ z i) →
    ∀ {off fBase fTop prev : ℝ}, 0 ≤ off → 0 ≤ fBase → 0 ≤ fTop → 0 ≤ prev →
    let rhs := fTop+prev+off*fBase
    let budget (k : ℕ) := P^(k*(n+2))*Real.exp ((k:ℝ)*(θ n))
    A₀ ≤ P^a₀ → D₀ ≤ P^a₀ → A₁ ≤ budget a₀*off → D₁ ≤ budget a₀*off → Dg₁ ≤ budget a₀ →
    U₀ ≤ P^a₀*fBase → R₀ ≤ P^a₀*fBase → labelTimeSobolevNorm Y.gradient b ≤ P^a₀*fBase →
    U₁ ≤ budget a₀*rhs → R₁ ≤ budget a₀*rhs → labelTimeSobolevNorm Y.gradient n ≤ budget a₀*rhs →
    F₁ ≤ budget a₀*fTop →
    ∃ U : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo target U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      labelTimeSobolevNorm U target ≤ budget d*rhs := by
  obtain ⟨C,K,hC,hK,hRegular⟩ := Sobolev.exists_finiteJacobiRegular_timeJets_from_predecessor
  obtain ⟨Km,hKm,hMomentum⟩ := exists_finiteMaterialMomentum_timeJets_twoOrders_of_predecessor
  let M (i : Fin 3) := (spatialAxisInsert i).comp (Complex.reCLM.compLpL 2 (volume : Measure Space))
  let cost := (12:ℝ)+C+K+Km+∑ i, ‖M i‖
  have hMpos : 0 ≤ ∑ i, ‖M i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (M i)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt cost (by norm_num : (1:ℝ) < 2)
  let e := a₀+k+3
  refine ⟨e*19,?_⟩
  intro T κ P b n target hP hb hbn hTarget ρ hρ hD S Fvol Y J hJ v hv hvS hVm hFiniteV A Z r p Q F H
    hZ hr hp hQ hF τ hH A₀ A₁ U₀ U₁ R₀ R₁ F₁ hA₀ hA₁ hU₀ hU₁ hR₀ hR₁ hF₁
    hA hUl hUh hRl hRh hFh Cj DC g Dg hCj hDC hg hDg G hSource a ha hgs hFinite Bg hBg hm hmg
    E D₀ D₁ Dg₁ hD₀ hD₁ hDg₁ hE hBgl ρmass mass hMass hLower G₀ S₀ hS₀ hReal
    off fBase fTop prev hoff hfBase hfTop hPrev rhs budget hA₀b hD₀b hA₁b hD₁b hDgb
    hU₀b hR₀b hG₀b hU₁b hR₁b hG₁b hF₁b
  let Q₀ := (3:ℝ)^(b+1)*U₀
  let Q₁ := (3:ℝ)^(n+1)*U₁
  let M₀ := R₀+U₀+labelTimeSobolevNorm Y.gradient b+(2:ℝ)^b*Km*(2*A₀*Q₀)
  let M₁ := R₁+U₁+labelTimeSobolevNorm Y.gradient n+(2:ℝ)^n*Km*(A₁*Q₀+A₀*Q₁)
  let R (k : ℕ) := C*(2:ℝ)^(k+1)*(3:ℝ)^(k+3)
  let L₀ := 12*M₀+R b*(2*A₀*U₀)
  let L₁ := 12*M₁+R n*(A₁*U₀+A₀*U₁)
  let N₀ := (3:ℝ)^(b+1)*(L₀+9*U₀)
  let N₁ := (3:ℝ)^(n+2)*(L₁+9*U₁)
  let L := F₁+(2:ℝ)^(n+1)*K*(D₁*N₀+D₀*N₁)+((2:ℝ)^(n+1)*(3:ℝ)^(n+2))*(Dg₁*L₁)
  let hVel (t : ℝ) (i j : Fin 3) :
      MemLp (Sobolev.partialCoeff (axis i) (v t j)) ⊤ (volume : Measure Space) :=
    hv t j [i] (by simp)
  have hA' (j : Fin 3) : ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+1 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
      HasSpatialWeakDerivativesTo (n+1) (A j t) ∧
      (∀ k ≤ b+1, spatialWordMaximum (A j t) k ≤ A₀) ∧
      (∀ k ≤ n+1, spatialWordMaximum (A j t) k ≤ A₁) :=
    (hA j).mono fun _ h => ⟨fun l hl => h.1 l (by omega),fun l e hl => h.2.1 l e (by omega),
      fun k hk => h.2.2.1 k (by omega),fun k hk => h.2.2.2 k (by omega)⟩
  have hQ₀ (i : Fin 3) : ‖timeSpatialWordControl (Q i) b‖ ≤ Q₀ :=
    norm_timeSpatialWordControl_le_of_wordNorm (Q i) b hU₀ fun j hj I =>
      (hUl i (List.ofFn I) (by simpa only [List.length_ofFn] using hj)).2
  have hQ₁ (i : Fin 3) : ‖timeSpatialWordControl (Q i) n‖ ≤ Q₁ :=
    norm_timeSpatialWordControl_le_of_wordNorm (Q i) n hU₁ fun j hj I =>
      (hUh i (List.ofFn I) (by simpa only [List.length_ofFn] using hj)).2
  have hQ₀pos : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hQ₁pos : 0 ≤ Q₁ := by dsimp only [Q₁]; positivity
  obtain ⟨V,hV₀,hV,hVl,hVh⟩ := hMomentum hb hbn Y J hJ v hVel hvS hVm
    (fun j l hl => hFiniteV j l (hl.trans (Nat.sub_le _ _))) Q A H hQ hH hA₀ hA₁ hA' hQ₀ hQ₁
  have hGra (k : ℕ) : 0 ≤ labelTimeSobolevNorm Y.gradient k := labelTimeSobolevNorm_nonneg _ _
  have hCost₀ : 0 ≤ (2:ℝ)^b*Km*(2*A₀*Q₀) := by positivity
  have hCost₁ : 0 ≤ (2:ℝ)^n*Km*(A₁*Q₀+A₀*Q₁) := by positivity
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀,Q₀]; have := hGra b; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁,Q₀,Q₁]; have := hGra n; positivity
  have hMl (i : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ b) :
      ‖r (I.map axis)‖+‖Q i (I.map axis)‖ ≤ M₀ ∧ ‖p (I.map axis)‖+‖V i (I.map axis)‖ ≤ M₀ := by
    constructor
    · exact ((add_le_add (hRl I hI).1 (hUl i I hI).2).trans
        (le_add_of_nonneg_right (hGra b))).trans (le_add_of_nonneg_right hCost₀)
    · have h := add_le_add (hRl I hI).2 (hVl i I hI)
      dsimp only [M₀]
      linarith only [h,hU₀]
  have hMh (i : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ n) :
      ‖r (I.map axis)‖+‖Q i (I.map axis)‖ ≤ M₁ ∧ ‖p (I.map axis)‖+‖V i (I.map axis)‖ ≤ M₁ := by
    constructor
    · exact ((add_le_add (hRh I hI).1 (hUh i I hI).2).trans
        (le_add_of_nonneg_right (hGra n))).trans (le_add_of_nonneg_right hCost₁)
    · have h := add_le_add (hRh I hI).2 (hVh i I hI)
      dsimp only [M₁]
      linarith only [h,hU₁]
  have hFormula (i : Fin 3) : ∀ᵐ t ∂τ,
      G i t = Sobolev.finiteJacobiRegularSourceL2 (hv t) (hCj t) (hDC t) (hg t) (hDg t)
        (Z [] t) (r [] t) (p [] t) (fun j => Q j [] t) (fun j => F j [] t) (fun j => V j [] t) i := by
    simpa only [hV₀] using hSource i
  obtain ⟨W,hW₀,hW,hWb⟩ := hRegular hb hbn v hv hvS hVm hFiniteV A Z r p Q V F
    hZ hr hp hQ hV hF hA₀ hA₁ hU₀ hU₁ hM₀ hM₁ hA hUl hUh hMl hMh
    Cj DC g Dg hCj hDC hg hDg G hFormula ha hgs hFinite Bg hBg hm hmg E hD₀ hD₁ hDg₁ hE hBgl
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀,R]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁,R]; positivity
  have hN₀ : 0 ≤ N₀ := by dsimp only [N₀]; positivity
  have hN₁ : 0 ≤ N₁ := by dsimp only [N₁]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hWrep (i : Fin 3) : ∀ᵐ t ∂τ, (fun x => S₀ i (t,x)) =ᵐ[volume] W i [] t := by
    rw [hW₀ i]
    exact hS₀ i
  have hWord (i : Fin 3) (I : List (Fin 3)) (hI : I.length ≤ target) : ‖W i (I.map axis)‖ ≤ L := by
    have hI₁ := hI.trans hTarget
    have hTwo := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hI₁
    have hThree := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.succ_le_succ hI₁)
    refine (hWb i I hI₁).trans ?_
    dsimp only [L]
    exact add_le_add (add_le_add (hFh i I hI)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo hK.le) (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul hTwo hThree (by positivity) (by positivity)) (by positivity))
  obtain ⟨U,hU,hUrep,hUbound⟩ := exists_originalJacobiSource_Sobolev_bound hMass hLower target G₀ W (fun i => (hW i).mono hTarget) S₀
    hWrep hReal (fun _ => L) (fun _ => hL) hWord
  have hθn := hθ n
  let z := P^(n+2)*Real.exp (θ n)
  let X := z^e
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hzLarge : P^(n+2) ≤ z :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hzP : P ≤ z := by
    have h := pow_le_pow_right₀ hP₁ (show 1 ≤ n+2 by omega)
    exact (by simpa only [pow_one] using h : P ≤ P^(n+2)).trans hzLarge
  have hzTwo : 2 ≤ z := hP.trans hzP
  have hz₁ : 1 ≤ z := one_le_two.trans hzTwo
  have hConst : cost ≤ X := hk.le.trans ((pow_le_pow_left₀ zero_le_two hzTwo k).trans
    (pow_le_pow_right₀ hz₁ (by dsimp only [e]; omega)))
  have hBudget (i : ℕ) : z^i = budget i := by
    dsimp only [z,budget]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (n+2) i]
  have hX₁₂ : 12 ≤ X := le_trans (by dsimp only [cost]; linarith only [hC,hK,hKm,hMpos]) hConst
  have hX₀ : 0 ≤ X := zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 12).trans hX₁₂)
  have hLowCap : P^a₀ ≤ X := (pow_le_pow_left₀ hP₀ hzP a₀).trans
    (pow_le_pow_right₀ hz₁ (by dsimp only [e]; omega))
  have hHighCap : budget a₀ ≤ X := by
    rw [← hBudget]
    exact pow_le_pow_right₀ hz₁ (by dsimp only [e]; omega)
  have hThree : (3:ℝ)^(n+3) ≤ X := calc
    _ ≤ (P^2)^(n+3) := pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ zero_le_two hP 2)) _
    _ = P^(2*(n+3)) := (pow_mul P 2 (n+3)).symm
    _ ≤ P^((n+2)*3) := pow_le_pow_right₀ hP₁ (by omega)
    _ = (P^(n+2))^3 := pow_mul P (n+2) 3
    _ ≤ z^3 := pow_le_pow_left₀ (by positivity) hzLarge 3
    _ ≤ X := pow_le_pow_right₀ hz₁ (by dsimp only [e]; omega)
  have hTwo : (2:ℝ)^(n+1) ≤ X :=
    ((pow_le_pow_left₀ zero_le_two (by norm_num : (2:ℝ) ≤ 3) _).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega))).trans hThree
  have hRhs : 0 ≤ rhs := by dsimp only [rhs]; positivity
  have hOffF : off*fBase ≤ rhs := le_add_of_nonneg_left (add_nonneg hfTop hPrev)
  have hTopRhs : fTop ≤ rhs := (le_add_of_nonneg_right hPrev).trans
    (le_add_of_nonneg_right (mul_nonneg hoff hfBase))
  have hFixed {w : ℝ} (hw : w ≤ P^a₀*fBase) : w ≤ X*fBase :=
    hw.trans (mul_le_mul_of_nonneg_right hLowCap hfBase)
  have hHigh {w : ℝ} (hw : w ≤ budget a₀*rhs) : w ≤ X*rhs :=
    hw.trans (mul_le_mul_of_nonneg_right hHighCap hRhs)
  have hFinal := jacobiRegular_order_cost_le hbn hX₁₂ hoff hfBase hRhs hOffF hTwo hThree
    ⟨hC.le,(by dsimp only [cost]; linarith only [hK,hKm,hMpos] : C ≤ cost).trans hConst⟩
    ⟨hK.le,(by dsimp only [cost]; linarith only [hC,hKm,hMpos] : K ≤ cost).trans hConst⟩
    ⟨hKm.le,(by dsimp only [cost]; linarith only [hC,hK,hMpos] : Km ≤ cost).trans hConst⟩
    ⟨hA₀.le,hA₀b.trans hLowCap⟩ ⟨hA₁,hA₁b.trans (mul_le_mul_of_nonneg_right hHighCap hoff)⟩
    ⟨hD₀.le,hD₀b.trans hLowCap⟩ ⟨hD₁,hD₁b.trans (mul_le_mul_of_nonneg_right hHighCap hoff)⟩
    ⟨hDg₁,hDgb.trans hHighCap⟩ ⟨hGra b,hFixed hG₀b⟩ ⟨hGra n,hHigh hG₁b⟩
    ⟨hU₀,hFixed hU₀b⟩ ⟨hU₁,hHigh hU₁b⟩ ⟨hR₀,hFixed hR₀b⟩ ⟨hR₁,hHigh hR₁b⟩
    ⟨hF₁,hF₁b.trans (mul_le_mul hHighCap hTopRhs hfTop hX₀)⟩
    ⟨hMpos,(by dsimp only [cost]; linarith only [hC,hK,hKm] : (∑ i, ‖M i‖) ≤ cost).trans hConst⟩
  refine ⟨U,hU,hUrep,hUbound.trans ?_⟩
  change (2:ℝ)^target*(∑ i, ‖M i‖*L) ≤ budget (e*19)*rhs
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hTarget)
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) hL)).trans
  rw [← Finset.sum_mul]
  refine hFinal.trans_eq ?_
  change (z^e)^19*rhs = budget (e*19)*rhs
  rw [← pow_mul,hBudget]

end ChaplyginBlowup.Acoustic
