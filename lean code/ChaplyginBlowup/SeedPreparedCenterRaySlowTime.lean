import ChaplyginBlowup.SeedPreparedParticleMapsForPhase
import ChaplyginBlowup.SeedPreparedRayFromCoefficients
import ChaplyginBlowup.SeedPhaseNormalTimeGrade
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.RayHistoryAmplitudeBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Read the old center ray and amplitude from the very same prepared
seed. The physical transport laws yield ordinary slow-time rates on the
closed interval, including both endpoint traces. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Ray

private theorem center_slice_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f : SpaceTime → F} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hf : ContDiffOn ℝ ∞ f (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    HasDerivWithinAt (fun s => f (s,0))
      (fderivWithin ℝ f (Icc (0:ℝ) T ×ˢ (univ : Set Space)) (t,0) (1,0)) (Icc 0 T) t := by
  have line : HasDerivWithinAt (fun s : ℝ => (s,(0:Space))) (1,0) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk ((hasDerivAt_const t (0:Space)).hasDerivWithinAt)
  have hMaps : MapsTo (fun s : ℝ => (s,(0:Space))) (Icc 0 T) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) :=
    fun _ hs => ⟨hs,mem_univ _⟩
  exact ((hf.differentiableOn (by simp) (t,0) (hMaps ht)).hasFDerivWithinAt).comp_hasDerivWithinAt
    t line hMaps

private theorem center_amplitude_nonzero {τ : ℝ} (hτ : 0 ≤ τ)
    {B : ℝ → Space →L[ℝ] Space} {n v : ℝ → Space}
    (hB : ContinuousOn B (Icc 0 τ))
    (hv : ∀ s ∈ Icc 0 τ, HasDerivWithinAt v (amplitudeRhs (B s) (n s) (v s)) (Icc 0 τ) s)
    (h₀ : v 0 ≠ 0) :
    ∀ s ∈ Icc 0 τ, v s ≠ 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let A := max C 0
  let W (s : ℝ) := Real.exp (2*A*s)*‖v s‖^2
  have hW (s : ℝ) (hs : s ∈ Icc 0 τ) :
      HasDerivWithinAt W
        (Real.exp (2*A*s)*(2*A*‖v s‖^2+2*inner ℝ (v s) (amplitudeRhs (B s) (n s) (v s))))
        (Icc 0 τ) s := by
    have hExp := (((hasDerivAt_id s).const_mul (2*A)).exp).hasDerivWithinAt (s := Icc 0 τ)
    apply (hExp.mul (hv s hs).norm_sq).congr_deriv
    dsimp only [id_eq]
    ring
  have hMono : MonotoneOn W (Icc 0 τ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hW s hs).continuousWithinAt)
      (fun s hs => (hW s (interior_subset hs)).mono interior_subset)
    intro s hs
    have hRate : ‖amplitudeRhs (B s) (n s) (v s)‖ ≤ A*‖v s‖ := by
      rw [amplitudeRhs_norm]
      exact (B s).le_of_opNorm_le ((hC s (interior_subset hs)).trans (le_max_left _ _)) _
    have hInner := neg_le_of_abs_le (abs_real_inner_le_norm (v s) (amplitudeRhs (B s) (n s) (v s)))
    have aux := mul_le_mul_of_nonneg_left hRate (norm_nonneg (v s))
    apply mul_nonneg (Real.exp_nonneg _)
    nlinarith only [hInner,aux]
  intro s hs hz
  have h := hMono ⟨le_rfl,hτ⟩ hs hs.1
  have hPos : 0 < W 0 := mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr h₀) 2)
  have hZero : W s = 0 := by simp [W,hz]
  exact (not_lt_of_ge (hZero ▸ h)) hPos

private theorem amplitudeRhs_scaled_matrix (r : ℝ) (B : Space →L[ℝ] Space) (m a : Space) :
    amplitudeRhs (r • B) m a = r • amplitudeRhs B m a := by
  simp only [amplitudeRhs,smul_apply,real_inner_smul_right,smul_add,smul_neg,smul_smul]
  congr 1
  apply congrArg (fun c : ℝ => c • m)
  ring

set_option maxHeartbeats 12000000 in
/-- The initial normal, amplitude and gradient and the two slow-time
equations are read on the original parent and its stored phase. -/
theorem PreparedFiniteSeedHistory.center_ray_slow_time
    {X τ μ speed A Q At Qt Bn Rn P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P r H Ht N w φ m a P₂ V K)
    (hX : 2 ≤ X) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let I := Icc (0:ℝ) τ
    let B (s : ℝ) := μ⁻¹ • fderiv ℝ (w.v (s/μ)) 0
    let n (s : ℝ) := m (s/μ,0)
    let v (s : ℝ) := a (s/μ,0)
    B 0 = baseMatrix X ∧ n 0 = axis 0 ∧ v 0 = (μ*(X^10)⁻¹) • axis 1 ∧
    ContinuousOn B I ∧
    ∀ s ∈ I, n s ≠ 0 ∧ v s ≠ 0 ∧ inner ℝ (n s) (v s) = 0 ∧
      HasDerivWithinAt n (-(B s).adjoint (n s)) I s ∧
      HasDerivWithinAt v (amplitudeRhs (B s) (n s) (v s)) I s := by
  intro I B n v
  let T := τ/μ
  let J := Icc (0:ℝ) T
  let S := J ×ˢ (univ : Set Space)
  let wv (z : SpaceTime) := w.v z.1 z.2
  have hT : 0 < T := div_pos hτ hμ
  have hJ₀ : (0:ℝ) ∈ J := ⟨le_rfl,hT.le⟩
  have maps : MapsTo (fun s : ℝ => s/μ) I J := fun _ hs =>
    ⟨div_nonneg hs.1 hμ.le,div_le_div_of_nonneg_right hs.2 hμ.le⟩
  have dslow (s : ℝ) : HasDerivWithinAt (fun t : ℝ => t/μ) μ⁻¹ I s := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id s).div_const μ).hasDerivWithinAt (s := I)
  have ray := data.first_ray_from_coefficients hX hτ hμ hN
  have particle := data.particle_maps_for_its_phase hX hτ hμ
  rcases particle with ⟨_,_,_,_,_,_,_,_,sym⟩
  rcases data with ⟨_,_,_,_,hBase,_,hW,hφ,hm,ha,_,_,geo,hφ₀,_⟩
  have hwv : ContDiffOn ℝ ∞ wv S := hW.fst
  have hZero : EqOn (fun t => w.v t 0) (fun _ => (0:Space)) J := by
    have hc : ContinuousOn (fun t => w.v t 0) J :=
      hwv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht => ⟨ht,mem_univ _⟩)
    apply EqOn.of_subset_closure _ hc continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hT.ne])
    intro t ht
    have odd : w.v t 0 = -w.v t 0 := by simpa only [neg_zero] using (sym t ht).1 (0:Space)
    have hz : (2:ℝ) • w.v t 0 = 0 := by rw [two_smul]; nth_rw 1 [odd]; exact neg_add_cancel _
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  have normalEq := seedPhaseNormal_closed_material hT hφ hwv hm
    (fun z hz => ⟨(geo z hz).1,(geo z hz).2.2⟩)
  have rawB : ContinuousOn (fun t => fderiv ℝ (w.v t) (0:Space)) J :=
    (closedSlab_spatialJacobian_time_derivative hT hwv).1.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,mem_univ _⟩)
  have slowB : ContinuousOn B I :=
    (rawB.comp (continuous_id.div_const μ).continuousOn maps).const_smul μ⁻¹
  have nrate (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt n (-(B s).adjoint (n s)) I s := by
    have ht := maps hs
    have d := center_slice_derivative ht hm
    have e := normalEq (s/μ,0) ⟨ht,mem_univ _⟩
    change fderivWithin ℝ m S (s/μ,0) (1,w.v (s/μ) 0) =
      -(fderiv ℝ (w.v (s/μ)) (0:Space)).adjoint (m (s/μ,0)) at e
    have zero : w.v (s/μ) 0 = 0 := hZero ht
    rw [zero] at e
    rw [e] at d
    simpa only [B,n,map_smul,smul_apply,neg_smul,smul_neg,Function.comp_def] using d.scomp s (dslow s) maps
  have vrate (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt v (amplitudeRhs (B s) (n s) (v s)) I s := by
    have ht := maps hs
    have d := center_slice_derivative ht ha
    have e := (ray.2 (s/μ,0) ⟨ht,mem_univ _⟩).2
    change fderivWithin ℝ a S (s/μ,0) (1,w.v (s/μ) 0) =
      amplitudeRhs (fderiv ℝ (w.v (s/μ)) (0:Space)) (m (s/μ,0)) (a (s/μ,0)) at e
    have zero : w.v (s/μ) 0 = 0 := hZero ht
    rw [zero] at e
    rw [e] at d
    simpa only [B,n,v,amplitudeRhs_scaled_matrix,Function.comp_def] using d.scomp s (dslow s) maps
  have B₀ : B 0 = baseMatrix X := by
    have hDiff := (seedBaseField_contDiff X).differentiable (by simp) (0:Space)
    dsimp only [B]
    rw [zero_div,hBase,fderiv_const_smul hDiff,(seedBaseField_center X).1,
      smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  have n₀ : n 0 = axis 0 := by
    dsimp only [n]
    rw [zero_div,(geo (0,0) ⟨hJ₀,mem_univ _⟩).1]
    have hPhase : (fun x => φ (0,x)) = innerSL ℝ (axis 0) := by
      funext x
      rw [hφ₀ x,innerSL_apply_apply,real_inner_comm,Newtonian.inner_axis]
    rw [hPhase]
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((innerSL ℝ (axis 0)).hasFDerivAt)).gradient
  have v₀ : v 0 = (μ*(X^10)⁻¹) • axis 1 := by
    dsimp only [v]
    rw [zero_div,ray.1 0,smul_zero,SpatialCutoff.cutoff_one (by simp),mul_one]
  have hv₀ : v 0 ≠ 0 := by
    rw [v₀]
    exact smul_ne_zero (mul_pos hμ (inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX) _))).ne'
      (norm_pos_iff.mp (by simp [axis,PiLp.norm_single]))
  exact ⟨B₀,n₀,v₀,slowB,fun s hs => ⟨(geo (s/μ,0) ⟨maps hs,mem_univ _⟩).2.1,
    center_amplitude_nonzero hτ.le slowB vrate hv₀ s hs,
    (ray.2 (s/μ,0) ⟨maps hs,mem_univ _⟩).1,nrate s hs,vrate s hs⟩⟩

/-- A bound for the actual slow-time gradient of the old seed base and
its first closed-time derivative. -/
def SeedBaseCenterGradientBound (τ μ G : ℝ) (w : Flow) : Prop :=
  let I := Icc (0:ℝ) τ
  let B (s : ℝ) := μ⁻¹ • fderiv ℝ (w.v (s/μ)) (0:Space)
  ∃ B₁ : ℝ → Space →L[ℝ] Space,
    ∀ s ∈ I, HasDerivWithinAt B (B₁ s) I s ∧ ‖B s‖ ≤ G ∧ ‖B₁ s‖ ≤ G^2

set_option maxHeartbeats 7000000 in
/-- Fixed seed preparation constants pay the actual old center matrix
and its time derivative uniformly before the seed scale and Mach number
are chosen. -/
theorem PreparedFiniteSeedHistory.center_base_gradient_slow_time_bounds
    {speed A Q At Qt Bn Rn P r H Ht : ℝ} (hr : 0 < r) (hH : 0 < H) (hHt : 0 < Ht) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P r H Ht N w φ m a P₂ V K →
      let I := Icc (0:ℝ) τ
      let B (s : ℝ) := μ⁻¹ • fderiv ℝ (w.v (s/μ)) 0
      ∃ B₁ : ℝ → Space →L[ℝ] Space,
        ∀ s ∈ I, HasDerivWithinAt B (B₁ s) I s ∧ ‖B s‖ ≤ G ∧ ‖B₁ s‖ ≤ G^2 := by
  have grades := PreparedFiniteSeedHistory.velocity_time_sup_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := Bn) (R := Rn) (P := P) hr hH hHt
  rcases grades with ⟨H₀,D,hH₀,hD,velocity⟩
  let C := 12*D*H₀
  let G := max 1 C
  have g1 : 1 ≤ G := le_max_left _ _
  have cG : C ≤ G := le_max_right _ _
  have gSq : G ≤ G^2 := le_self_pow₀ g1 (by decide)
  refine ⟨G,g1,?_⟩
  intro X τ μ ht hm hu N w φ m a P₂ V K hist I B
  let T := τ/μ
  let J := Icc (0:ℝ) T
  let S := J ×ˢ (univ : Set Space)
  let wv (z : SpaceTime) := w.v z.1 z.2
  let Jv (z : SpaceTime) := fderiv ℝ (w.v z.1) z.2
  have hT : 0 < T := div_pos ht hm
  have smooth : ContDiffOn ℝ ∞ wv S := by
    rcases hist with ⟨_,_,_,_,_,_,hW,_⟩
    exact hW.fst
  let Dv (z : SpaceTime) := fderivWithin ℝ Jv S z (1,0)
  let B₁ (s : ℝ) := (μ⁻¹)^2 • Dv (s/μ,0)
  have smJ : ContDiffOn ℝ ∞ Jv S := (closedSlab_spatialJacobian_time_derivative hT smooth).1
  have vjets := velocity ht hm hu hist
  have jets (t : J) (i : ℕ) (hi : i ≤ 1) := spatialJacobian_time_sup_grade hT
    (mul_nonneg hH₀.le (pow_nonneg hm.le (if i=0 then 1 else 2 : ℕ))) hD.le
    i t wv smooth (vjets t i hi)
  have maps : MapsTo (fun s : ℝ => s/μ) I J := fun _ hs =>
    ⟨div_nonneg hs.1 hm.le,div_le_div_of_nonneg_right hs.2 hm.le⟩
  refine ⟨B₁,?_⟩
  intro s hs
  have h := maps hs
  let t : J := ⟨s/μ,h⟩
  have dslow : HasDerivWithinAt (fun u : ℝ => u/μ) μ⁻¹ I s := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id s).div_const μ).hasDerivWithinAt (s := I)
  have phys := center_slice_derivative h smJ
  have dB := ((phys.scomp s dslow maps).const_smul μ⁻¹)
  refine ⟨?_,?_,?_⟩
  · simpa only [B,B₁,Jv,Dv,Pi.smul_def,Function.comp_def,smul_smul,pow_two] using dB
  · have jet : ‖Jv (s/μ,0)‖ ≤ C*μ := by
      simpa [C,t,Jv,wv,orderedDerivativeWithin,orderedDerivative,mul_assoc] using jets t 0 (by decide) [] 0
    change ‖μ⁻¹ • Jv (s/μ,0)‖ ≤ G
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    calc
      _ ≤ μ⁻¹*(C*μ) := mul_le_mul_of_nonneg_left jet (inv_nonneg.mpr hm.le)
      _ = C := by field_simp
      _ ≤ G := cG
  · have jet : ‖Dv (s/μ,0)‖ ≤ C*μ^2 := by
      simpa [C,t,Dv,Jv,wv,orderedDerivativeWithin,orderedDerivative,mul_assoc] using jets t 1 le_rfl [] 0
    change ‖(μ⁻¹)^2 • Dv (s/μ,0)‖ ≤ G^2
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (μ⁻¹)^2*(C*μ^2) := mul_le_mul_of_nonneg_left jet (sq_nonneg _)
      _ = C := by field_simp
      _ ≤ G^2 := cG.trans gSq

end ChaplyginBlowup.Seed
