import ChaplyginBlowup.NewtonFirstRadiusOfNegativeForce
import ChaplyginBlowup.NewtonQuadraticNormalization

/-! Read the first normalized Newton step from the exact physical
linear solve and the coherent lifts of that same correction and source. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 6900000 in
theorem exists_normalizedNewtonFirstRadius_of_physical_step
    {C B₀ : ℝ} (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G freq : ℝ},
      1 ≤ G → 1 ≤ freq → Real.log freq ≤ G →
      ∀ {E F G₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [Zero G₀]
        {X Y : ℕ → Type*} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
        [∀ m, NormedAddCommGroup (Y m)] [∀ m, NormedSpace ℝ (Y m)]
        (P : ∀ m, X m →L[ℝ] E) (Q : ∀ m, Y m →L[ℝ] F),
      (∀ m, Function.Injective (P m)) → (∀ m, Function.Injective (Q m)) →
      ∀ (k : ℝ) (A : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (L : E → G₀)
        (n : ℕ) (base z : E) (Z : ∀ m, X m) (S : ∀ m, Y m),
      let u := base+z
      let r := iterationRadius 1 n
      let δ := radiusLoss n
      let N : F := (k • A) u+(k • B) u u
      let D (w : E) : F := (k • A) w+(k • B) u w+(k • B) w u
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B₀*G)) →
      carlemanOrderNorm (r*G) freq P z ≤ 1 →
      (∀ m, P m (Z m) = u) → (∀ m, Q m (S m) = -(k • (A u+B u u))) →
      (∃ (w : E) (H : ∀ m, X m),
        k • (A w+B u w+B w u) = -(k • (A u+B u u)) ∧ L w = 0 ∧
        (∀ m, P m (H m) = w) ∧
        ∀ m, ‖H m‖ ≤ Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6)*
          (‖S m‖+(1+‖Z (m+2)‖)*‖S 0‖)) →
      ∃ w : E, D w = -N ∧ L w = 0 ∧
        carlemanOrderNorm ((r+δ)*G) freq P w ≤
          ENNReal.ofReal (Real.exp (K*G*δ⁻¹^15))*carlemanOrderNorm (r*G) freq Q N := by
  obtain ⟨K,hK,hRun⟩ := exists_carlemanOrderNorm_first_radius_of_negative_force hC hB₀
  refine ⟨K,hK,?_⟩
  intro G freq hG hf hLog E F G₀ iE iEN iF iFN iG X Y iX iXN iY iYN P Q hP hQ k A B L n
    base z Z S u r δ N D hBase hz hZ hS hSolve
  obtain ⟨w,H,hEq,hL,hH,hBound⟩ := hSolve
  have hNeg (m : ℕ) : Q m (S m) = -N :=
    (hS m).trans (congrArg Neg.neg (scaledQuadraticResidual_eq k A B u)).symm
  have hNorm := @hRun G freq hG hf hLog E F iE iEN iF iFN X Y iX iXN iY iYN P Q hP hQ
    n base z w N Z H S hBase hz hZ hH hNeg hBound
  exact ⟨w,scaledQuadraticNewtonEquation_of_physical k A B u w hEq,hL,hNorm⟩

end ChaplyginBlowup.Newton
