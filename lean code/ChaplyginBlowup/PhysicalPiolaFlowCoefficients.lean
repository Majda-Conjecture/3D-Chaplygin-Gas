import ChaplyginBlowup.PhysicalScalarFlowSobolev
import ChaplyginBlowup.ConjugatedPiolaDriftNorm
import ChaplyginBlowup.AcousticPressureSoundSpeedBudget
import ChaplyginBlowup.FlowDeterminantCoefficient

/-! The Eulerian functions composed with the particle flow in the two-source
estimate are the density perturbation obtained from the sound speed, the
velocity Jacobian, and its skew part with the conjugating drift. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Sobolev

private theorem wordBound_mono {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {f : Space → K} {m n : ℕ} {B C : ℝ}
    (h : CoordinateL2Bound f n B) (hm : m ≤ n) (hB : B ≤ C) : CoordinateL2Bound f m C := by
  intro l hl
  have H := h l (hl.trans hm)
  exact ⟨H.1,H.2.trans hB⟩

/-- A single high-order physical background norm bounds the three
coefficients before the change of coordinates. The velocity derivative
uses one further order of the original background velocity. -/
theorem eulerianPiolaCoefficients_bounds {a R t P : ℝ} (hP : 2 ≤ P) (hR : 0 < R)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ (fun x => c (t,x))) (hv : ContDiff ℝ ∞ (fun x => v (t,x)))
    (hRange : ∀ x, c (t,x) ∈ Icc P⁻¹ P) {k : ℕ} (hk : 0 < k) {V : ℝ} (hV : 0 < V)
    (hC : ∀ j ≤ k, MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ V)
    (hVel : ∀ j ≤ k+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
      lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ V) :
    let f (x : Space) := (c (t,x))⁻¹-1
    let J (x : Space) := spatialOperatorEntries (velocityJacobian v (t,x))
    let L (x : Space) := spatialOperatorEntries (velocitySkew v (t,x)+conjugatingTransport a R v (t,x) • 1)
    let S := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)
    let W := |a| * (max 1 R⁻¹)^(k+1)*(2:ℝ)^((k+1)^2)
    let U := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
    let B := (S+‖spatialOperatorEntries‖*(3+‖U‖*((2:ℝ)^k*W)))*V
    (ContDiff ℝ ∞ f ∧ CoordinateL2Bound f k B) ∧
      (ContDiff ℝ ∞ J ∧ CoordinateL2Bound J k B) ∧ (ContDiff ℝ ∞ L ∧ CoordinateL2Bound L k B) := by
  intro f J L S W U B
  have hS : 0 ≤ S := mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) (Real.exp_pos _).le
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hTerm : 0 ≤ ‖U‖*((2:ℝ)^k*W) := by positivity
  have hMat : 0 ≤ ‖spatialOperatorEntries‖ := spatialOperatorEntries.opNorm_nonneg
  have hBudget : S*V ≤ B := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hMat (by linarith only [hTerm]))) hV.le
  have hRho := inverseSoundDensity_coefficient_bounds hP hk (le_refl k) hRange hc hV hV
    (fun j hj => (hC j hj).1) (fun j hj => (hC j hj).2) (fun j hj => (hC j hj).2)
  have hRawJ : ContDiff ℝ ∞ (fun x => velocityJacobian v (t,x)) := hv.fderiv_right (by simp)
  have hJ : CoordinateL2Bound (fun x => velocityJacobian v (t,x)) k V := by
    intro l hl
    have H := hVel (l.length+1) (Nat.succ_le_succ hl)
    have D := lpNorm_velocityJacobian_coordinate_le hv l H.1
    exact ⟨D.1,D.2.trans H.2⟩
  have hVS : CoordinateL2Bound (fun x => v (t,x)) k V := by
    intro l hl
    have H := hVel l.length (hl.trans (Nat.le_succ _))
    have D := orderedCoordinate_norm_le_iterated hv l H.1
    exact ⟨D.1,D.2.trans H.2⟩
  have hDrift := conjugatedPiolaDrift_coordinateBound (a := a) hR hv hV.le hVS hVel
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hΩ : ContDiff ℝ ∞ (fun x => velocitySkew v (t,x)) :=
    hRawJ.sub (adj.toContinuousLinearEquiv.contDiff.comp hRawJ)
  have hβ : ContDiff ℝ ∞ (fun x => conjugatingTransport a R v (t,x)) :=
    hv.inner ℝ (conjugatingLogGradient_contDiff a hR)
  refine ⟨⟨hRho.1.sub contDiff_const,?_⟩,⟨spatialOperatorEntries.contDiff.comp hRawJ,?_⟩,
    ⟨spatialOperatorEntries.contDiff.comp (hΩ.add (U.contDiff.comp hβ)),?_⟩⟩
  · intro l hl
    exact ⟨hRho.2.1 (l.map axis) (by simpa only [List.length_map] using hl),
      (hRho.2.2.2 l hl).trans hBudget⟩
  · apply wordBound_mono (hJ.map spatialOperatorEntries hRawJ) le_rfl
    apply mul_le_mul_of_nonneg_right _ hV.le
    exact (le_mul_of_one_le_right hMat (by linarith only [hTerm] : 1 ≤ 3+‖U‖*((2:ℝ)^k*W))).trans
      (le_add_of_nonneg_left hS)
  · apply wordBound_mono hDrift le_rfl
    change ‖spatialOperatorEntries‖*((2+‖U‖*((2:ℝ)^k*W))*V) ≤ B
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hV.le
    exact (mul_le_mul_of_nonneg_left (add_le_add (by norm_num : (2:ℝ) ≤ 3) le_rfl) hMat).trans
      (le_add_of_nonneg_left hS)

/-- On the very same particle flow, the determinant expansion and the
change of variables give the Lagrangian mass, velocity Jacobian and
drift bounds. The high flow displacement and high sound/velocity data
occur linearly in the result. -/
theorem exists_physicalPiolaFlowCoefficients_at_order :
    ∃ Cₛ Cₘ Cw : ℝ, 0 < Cₛ ∧ 0 < Cₘ ∧ 0 < Cw ∧
    ∀ {a R t P : ℝ}, 2 ≤ P → 0 < R → ∀ {g m : ℕ}, 4 ≤ m →
    ∀ (X v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let Y (x : Space) := X (t,x)
    let ρ (z : SpaceTime) := (c z)⁻¹
    let F (x : Space) := spatialOperatorEntries (velocityJacobian X (t,x)-1)
    let A (x : Space) := spatialOperatorEntries (velocityJacobian v (t,Y x))
    let D (x : Space) := spatialOperatorEntries (velocitySkew v (t,Y x)+conjugatingTransport a R v (t,Y x) • 1)
    ContDiff ℝ ∞ (fun x => c (t,x)) → ContDiff ℝ ∞ (fun x => v (t,x)) →
    (∀ x, c (t,x) ∈ Icc P⁻¹ P) → ∀ {d J K L N₀ N₁ V₀ V₁ : ℝ}, 1 ≤ J → 1 ≤ K →
    K ≤ P^g → J ≤ 6*K^6 → 0 < N₀ → 0 < N₁ → 0 < V₀ → 0 < V₁ →
    hasPhysicalCompositionBounds Y 4 d J K L N₀ → hasPhysicalCompositionBounds Y m d J K L N₁ →
    CoordinateL2Bound F 4 N₀ → CoordinateL2Bound F m N₁ →
    let physical (k : ℕ) (V : ℝ) :=
      (∀ j ≤ k, MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ V) ∧
      (∀ j ≤ k+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ V)
    physical 4 V₀ → physical m V₁ →
    let U := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
    let W (k : ℕ) := |a| * (max 1 R⁻¹)^(k+1)*(2:ℝ)^((k+1)^2)
    let B (k : ℕ) (V : ℝ) := (P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)+
      ‖spatialOperatorEntries‖*(3+‖U‖*((2:ℝ)^k*W k)))*V
    let E (k : ℕ) := 1+2*K*J+P^((6*g+3)*(k+1))*Real.exp
      ((8+Real.log (max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖))*
        (((k:ℝ)+1)^3*max 1 (Real.log ((k:ℝ)+2))))
    let density (k : ℕ) (V N : ℝ) := E k*((3:ℝ)^k*B k V+Cₛ*B 4 V₀*N)
    let matrix := 9*(E m*((3:ℝ)^m*B m V₁+Cₘ*B 4 V₀*N₁))
    let detBound (k : ℕ) (N : ℝ) := (2+‖spatialOperatorEntries‖*(K+1))^(11*(k+1))*
      Real.exp (5*((k:ℝ)+1)^3)*((3:ℝ)^k*N)
    let mass := density m V₁ N₁+detBound m N₁+(2:ℝ)^m*Cw*
      max (density m V₁ N₁*detBound 4 N₀) (density 4 V₀ N₀*detBound m N₁)
    CoordinateL2Bound (fun x => lagrangianMass X ρ (t,x)-1) m mass ∧
      CoordinateL2Bound A m matrix ∧ CoordinateL2Bound D m matrix := by
  obtain ⟨Cₛ,hCₛ,scalarComp⟩ := exists_scalarComposition_of_fixed_and_high_physicalWords
  obtain ⟨Cₘ,hCₘ,matrixComp⟩ := exists_matrixComposition_of_fixed_and_high_physicalWords
  obtain ⟨Cw,hCw,massBound⟩ := exists_lagrangianMass_coordinateBound_of_flow
  refine ⟨Cₛ,Cₘ,Cw,hCₛ,hCₘ,hCw,?_⟩
  intro a R t P hP hR g m hm X v c Y ρ F A D hc hv hRange d J K L N₀ N₁ V₀ V₁ hJ hK
    hKa hJK hN₀ hN₁ hV₀ hV₁ hy₀ hy₁ hF₀ hF₁ physical hPhys₀ hPhys₁ U W B E density matrix detBound mass
  have hPpos := zero_lt_two.trans_le hP
  have hK₀ := zero_le_one.trans hK
  have hJ₀ := zero_le_one.trans hJ
  have hB (k : ℕ) {V : ℝ} (hV : 0 < V) : 0 < B k V := by
    have H : 0 ≤ W k := by dsimp only [W]; positivity
    dsimp only [B]
    positivity
  have hE (k : ℕ) : 0 < E k := by dsimp only [E]; positivity
  have hD₀ : 0 < density 4 V₀ N₀ := by
    dsimp only [density]
    exact mul_pos (hE 4) (add_pos (mul_pos (by positivity) (hB 4 hV₀))
      (mul_pos (mul_pos hCₛ (hB 4 hV₀)) hN₀))
  have C₀ := eulerianPiolaCoefficients_bounds (a := a) hP hR hc hv hRange (by decide : 0 < 4)
    hV₀ hPhys₀.1 hPhys₀.2
  have C₁ := eulerianPiolaCoefficients_bounds (a := a) hP hR hc hv hRange (by omega : 0 < m)
    hV₁ hPhys₁.1 hPhys₁.2
  let rho (x : Space) := ρ (t,x)-1
  have hLo : CoordinateL2Bound rho 3 (B 4 V₀) := wordBound_mono C₀.1.2 (by decide) le_rfl
  have rho₀ : CoordinateL2Bound (rho ∘ Y) 4 (density 4 V₀ N₀) :=
    scalarComp hP hy₀ hJ hK hKa hJK hN₀ (hB 4 hV₀) (hB 4 hV₀).le rho C₀.1.1 hLo C₀.1.2
  have rho₁ : CoordinateL2Bound (rho ∘ Y) m (density m V₁ N₁) :=
    scalarComp hP hy₁ hJ hK hKa hJK hN₁ (hB 4 hV₀) (hB m hV₁).le rho C₁.1.1 hLo C₁.1.2
  have matrixAt {f : Space → SpatialMatrixEntries} (hf : ContDiff ℝ ∞ f)
      (lo : CoordinateL2Bound f 4 (B 4 V₀)) (hi : CoordinateL2Bound f m (B m V₁)) :
      CoordinateL2Bound (f ∘ Y) m matrix :=
    matrixComp hP hy₁ hJ hK hKa hJK hN₁ (hB 4 hV₀) (hB m hV₁).le f hf
      (wordBound_mono lo (by decide) le_rfl) hi
  refine ⟨?_,matrixAt C₁.2.1.1 C₀.2.1.2 C₁.2.1.2,matrixAt C₁.2.2.1 C₀.2.2.2 C₁.2.2.2⟩
  have hFs : ContDiff ℝ ∞ F := spatialOperatorEntries.contDiff.comp
    ((hy₁.1.fderiv_right (by simp)).sub contDiff_const)
  have hJacSize {k : ℕ} {N : ℝ} (hN : 0 < N) (hw : CoordinateL2Bound F k N) (r : ℕ) (hr : r ≤ k) :
      MemLp (iteratedFDeriv ℝ r F) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ r F) 2 volume ≤ (3:ℝ)^k*N := by
    have h := lpNorm_iteratedFDeriv_le_coordinateWords hFs r volume hN.le
      (fun l hl => hw l (hl.le.trans hr))
    exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) hN.le)⟩
  let Pj := 2+‖spatialOperatorEntries‖*(K+1)
  have hPj : 2 ≤ Pj := le_add_of_nonneg_right (mul_nonneg spatialOperatorEntries.opNorm_nonneg (by linarith only [hK]))
  have hPoint (x : Space) : ‖F x‖ ≤ Pj := calc
    _ ≤ ‖spatialOperatorEntries‖*‖velocityJacobian X (t,x)-1‖ := spatialOperatorEntries.le_opNorm _
    _ ≤ ‖spatialOperatorEntries‖*(K+1) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add ((hy₁.2.2.2.1 x).1) (by simp))) spatialOperatorEntries.opNorm_nonneg
    _ ≤ Pj := le_add_of_nonneg_left zero_le_two
  have hρs : ContDiff ℝ ∞ (fun x => ρ (t,x)) :=
    hc.inv (fun x => ((inv_pos.mpr hPpos).trans_le (hRange x).1).ne')
  exact massBound hPj hy₁.1 hρs (by decide : 4 ≤ 4) hm hD₀
    (mul_pos (by positivity) hN₀) (mul_pos (by positivity) hN₁) hPoint
    (hJacSize hN₀ hF₀) (hJacSize hN₁ hF₁) (fun l hl => (rho₀ l hl).2) rho₁

end ChaplyginBlowup.Acoustic
