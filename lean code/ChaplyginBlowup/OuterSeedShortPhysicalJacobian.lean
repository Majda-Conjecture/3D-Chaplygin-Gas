import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedThirdInitialAxialGeometry
import ChaplyginBlowup.SeedRayOrientation

/-! On the central unit ball the localized initial velocity is exactly linear.
The closed-cylinder time grades then keep its normalized Jacobian and the phase
normal close to their initial values through the physical seed interval. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem central_seed_jacobian (X : ℝ) {x : Space} (hx : ‖x‖ < 1) :
    fderiv ℝ (seedBaseField X) x = baseMatrix X := by
  have nh : {y : Space | ‖y‖ < 1} ∈ nhds x := (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  have cutoff : seedBaseCutoff =ᶠ[nhds x] 1 := Filter.mem_of_superset nh (fun _ h => seedBaseCutoff_one h.le)
  have linear : seedBaseField X =ᶠ[nhds x] (baseMatrix X : Space → Space) :=
    cutoff.eventually_nhds.mono (fun _ h => VectorPotential.localized_eq_linear h (base_trace X))
  exact linear.fderiv_eq.trans (baseMatrix X).fderiv

private theorem fixed_spatial_time_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T B : ℝ} {u : SpaceTime → E} (x : Space) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ u S → (∀ s ∈ I, ‖fderivWithin ℝ u S (s,x) (1,0)‖ ≤ B) →
    ‖u (t,x)-u (0,x)‖ ≤ B*t := by
  intro I S sm bound
  have path (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun s => u (s,x))
      (fderivWithin ℝ u S (s,x) (1,0)) I s :=
    ((sm.differentiableOn (by simp) _ ⟨hs,mem_univ x⟩).hasFDerivWithinAt).comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s I).prodMk (hasDerivWithinAt_const s I x)) (fun _ h => ⟨h,mem_univ x⟩)
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' path
    (fun s hs => bound s (Ico_subset_Icc_self hs)) t ht

theorem PreparedFiniteSeedHistory.short_physical_jacobian_and_normal
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ : ℝ}, 2 ≤ X → 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    ∀ t ∈ Icc (0:ℝ) (τ/μ), ∀ x : Space,
      ‖fderiv ℝ (w.v t) x‖ ≤ C*μ ∧ ‖m (t,x)-axis 0‖ ≤ C*τ ∧
        (‖x‖ < 1 → ‖μ⁻¹ • fderiv ℝ (w.v t) x-baseMatrix X‖ ≤ C*τ) := by
  obtain ⟨H,D,hH,hD,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨G,Dm,hG,_,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  let C := max 1 (max (12*D*H) G)
  have Jcap : 12*D*H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have Ncap : G ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro X τ μ hx ht hm hu N w φ m a P₂ V K hist t st x
  let T := τ/μ
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let v (z : SpaceTime) := w.v z.1 z.2
  let J (z : SpaceTime) := fderiv ℝ (w.v z.1) z.2
  have tp : 0 < T := div_pos ht hm
  have time : μ*t ≤ τ := (mul_comm μ t).le.trans ((le_div_iff₀ hm).mp st.2)
  have data := hist
  obtain ⟨_,_,_,_,ini,_,W,_,sm,_,_⟩ := data
  have dv := velocity ht hm hu hist
  have jsm : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet tp v W.fst).1
  have gj (s : I) (n : ℕ) (hn : n ≤ 1) := spatialJacobian_time_sup_grade tp
    (mul_nonneg hH.le (pow_nonneg hm.le (if n=0 then 1 else 2 : ℕ))) hD.le n s v W.fst (dv s n hn)
  have first : ‖J (t,x)‖ ≤ (12*D*H)*μ := by
    simpa [J,v,orderedDerivativeWithin,orderedDerivative,mul_assoc] using gj ⟨t,st⟩ 0 (by decide) [] x
  refine ⟨first.trans (mul_le_mul_of_nonneg_right Jcap hm.le),?_,?_⟩
  · have g := normal ht hm hu hist
    have diff := fixed_spatial_time_change x st sm (fun s hs => (show
      ‖fderivWithin ℝ m S (s,x) (1,0)‖ ≤ G*μ by
        simpa [orderedDerivativeWithin,orderedDerivative] using g ⟨s,hs⟩ 1 le_rfl [] x))
    rw [(hist.initial_amplitude_axial tp hx x).2.1] at diff
    calc
      _ ≤ (G*μ)*t := diff
      _ = G*(μ*t) := mul_assoc ..
      _ ≤ _ := mul_le_mul Ncap time (mul_nonneg hm.le st.1) ((zero_le_one.trans (le_max_left 1 _)) : 0 ≤ C)
  · intro near
    have variation := fixed_spatial_time_change x st jsm (fun s hs => (show
      ‖fderivWithin ℝ J S (s,x) (1,0)‖ ≤ (12*D*H)*μ^2 by
        simpa [J,v,orderedDerivativeWithin,orderedDerivative,mul_assoc] using gj ⟨s,hs⟩ 1 le_rfl [] x))
    have J0 : J (0,x) = μ • baseMatrix X := by
      change fderiv ℝ (w.v 0) x = _
      rw [ini,fderiv_const_smul ((seedBaseField_contDiff X).differentiable (by simp) x),central_seed_jacobian X near]
    have eq : μ⁻¹ • J (t,x)-baseMatrix X = μ⁻¹ • (J (t,x)-J (0,x)) := by
      rw [smul_sub,J0,smul_smul,inv_mul_cancel₀ hm.ne',one_smul]
    change ‖μ⁻¹ • J (t,x)-baseMatrix X‖ ≤ _
    rw [eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    calc
      _ ≤ μ⁻¹*((12*D*H)*μ^2*t) := mul_le_mul_of_nonneg_left variation (inv_nonneg.mpr hm.le)
      _ = (12*D*H)*(μ*t) := by field_simp
      _ ≤ _ := mul_le_mul Jcap time (mul_nonneg hm.le st.1) ((zero_le_one.trans (le_max_left 1 _)) : 0 ≤ C)

end ChaplyginBlowup.Seed
