import ChaplyginBlowup.SeedActualRayTimeGrades
import ChaplyginBlowup.SeedPreparedLogSoundAllTime
import ChaplyginBlowup.SeedPreparedLongitudinalAllTime
import ChaplyginBlowup.SeedFirstAcousticCoefficientsAllTime

/-! All finite time orders of the two spatial coefficients in the actual
incoming P₂, on the same background and ray as the finite history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_first_acoustic_time_coefficients (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C : ℝ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
    1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 ≤ N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Y := (X^1000)^(b+1)
      let f := normalizedPrimitive period (profile (angularWidth X))
      let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
      let J (z : SpaceTime) := fderiv ℝ (w.v z.1) z.2
      let h (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
      let v (z : SpaceTime) := (seedLogSoundGradient c z (a z)-spatialDivergence a z) • h z
      let s (z : SpaceTime) := 2*⟪(c z*‖m z‖^2)⁻¹ • m z,J z (a z)⟫_ℝ
      (∀ z ∈ S, ∀ θ, P₂ (z,θ) = (f θ • v z,f θ*s z)) ∧
      ContDiffOn ℝ ∞ v S ∧ ContDiffOn ℝ ∞ s S ∧ ∀ (t : I) i, i ≤ b →
        let d := List.replicate i ((1,0):SpaceTime)
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S d v (t,x)) (C*Y^4*μ^(if i = 0 then 1 else 2)) (C*Y) ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S d s (t,x)) (C*Y^4*μ^2) (C*Y) ∧
        SpatialGevreyL2 (fun x => orderedDerivativeWithin S d a (t,x)) (C*Y^4*μ^(if i = 0 then 1 else 2)) (C*Y) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,Ca,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,ha,choose⟩ :=
    exists_actualSeed_amplitude_time_grades b
  obtain ⟨Cn,Dn,hn,hdn,normal⟩ := PreparedFiniteSeedHistory.longitudinal_multiplier_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  obtain ⟨Cq,Dq,hq,hdq,pressure⟩ := PreparedFiniteSeedHistory.log_sound_gradient_time_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Cv,Dv,hv,hdv,vel⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨F,hF,use⟩ := first_acoustic_coefficients_all_time b
  let Cj := 12*Dv*Cv
  let E := 1+Ca+Cn+Dn+Cq+Dq+Cj+4*Dv
  let C := F*E^4+8*E
  have hj : 0 ≤ Cj := by dsimp only [Cj]; positivity
  have hE : 1 ≤ E := by dsimp only [E]; linarith
  have e₀ := zero_le_one.trans hE
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,hτ₀,lt_min hμ₀ zero_lt_one,hs,hA,hQ,
    hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,?_⟩
  intro X hx τ μ hτ leτ hμ leμ N hN
  obtain ⟨w,φ,m,a,P₂,V,K,hist,amplitude⟩ := choose X hx hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S Y f c J h v s
  have hu := leμ.trans (min_le_right _ _)
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨sm,sb,mult⟩ := normal hτ hμ hu hist
  obtain ⟨sq,logGrad⟩ := pressure hτ hμ hu hist
  have vRates := vel hτ hμ hu hist
  obtain ⟨_,pv,_,_,_,_,base,_,_,sa,_,_,_,_,_,_,ps,_⟩ := hist
  let bc (z : SpaceTime) := (c z*‖m z‖^2)⁻¹ • m z
  have sJ : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT _ base.fst).1
  have rep (z : SpaceTime) (hz : z ∈ S) (θ : ℝ) : P₂ (z,θ) = (f θ • v z,f θ*s z) := by
    apply Prod.ext
    · rw [pv (z,θ) ⟨hz,mem_univ θ⟩]
      dsimp only [v,h,f,seedLogSoundGradient,c]
      simp only [smul_apply,smul_eq_mul,smul_smul,div_eq_mul_inv,inv_inv]
      congr 1
      ring
    · rw [ps (z,θ) ⟨hz,mem_univ θ⟩]
      dsimp only [f,s,c,J]
      simp only [real_inner_smul_left,div_eq_mul_inv]
      ring
  have x₁ : 1 ≤ X^1000 := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hx)
  have y₁ : 1 ≤ Y := one_le_pow₀ x₁
  let H := E*Y
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hE y₁
  have H₀ := zero_le_one.trans hH
  have dom {k : ℝ} (hk : k ≤ E) : k ≤ H := hk.trans (le_mul_of_one_le_right e₀ y₁)
  have A_ : Ca*(X^1000)^b ≤ H := mul_le_mul (by dsimp only [E]; linarith)
    (pow_le_pow_right₀ x₁ (by omega)) (pow_nonneg (zero_le_one.trans x₁) _) e₀
  have R_ : Ca*X^1000 ≤ H := by
    calc
      _ = Ca*(X^1000)^1 := by rw [pow_one]
      _ ≤ _ := mul_le_mul (by dsimp only [E]; linarith) (pow_le_pow_right₀ x₁ (by omega))
        (pow_nonneg (zero_le_one.trans x₁) _) e₀
  have nn := dom (show Cn ≤ E by dsimp only [E]; linarith)
  have nR := dom (show Dn ≤ E by dsimp only [E]; linarith)
  have qq := dom (show Cq ≤ E by dsimp only [E]; linarith)
  have qR := dom (show Dq ≤ E by dsimp only [E]; linarith)
  have jj := dom (show Cj ≤ E by dsimp only [E]; linarith)
  have jR := dom (show 4*Dv ≤ E by dsimp only [E]; linarith)
  have rates (t : I) := use hT hH hμ.le hu t a h bc (seedLogSoundGradient c) J sa sm sb sq sJ
    (fun k hk => spatialGevreyL2_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right A_ (pow_nonneg hμ.le _)) R_ (amplitude t k hk))
    (fun k hk => spatialGevreySup_mono (by positivity) hdn.le
      (mul_le_mul_of_nonneg_right nn (pow_nonneg hμ.le _)) nR (mult t k hk).1)
    (fun k hk => spatialGevreySup_mono (by positivity) hdn.le
      ((mul_le_of_le_one_right hn.le (pow_le_one₀ hμ.le hu)).trans nn) nR (mult t k hk).2)
    (fun k hk => spatialGevreySup_mono (by positivity) hdq.le
      (mul_le_mul_of_nonneg_right qq (sq_nonneg μ)) qR (logGrad t k hk))
    (fun k hk => by
      have weak : μ^(if k = 0 then 1 else 2 : ℕ) ≤ μ := by
        split <;> simp only [pow_one,pow_two] <;> nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hu)]
      have vg := spatialGevreySup_mono (by positivity) hdv.le (mul_le_mul_of_nonneg_left weak hv.le) le_rfl (vRates t k hk)
      have grad := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) hdv.le k t _ base.fst vg
      exact spatialGevreySup_mono (by positivity) (by positivity)
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right jj hμ.le)) jR grad)
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  refine ⟨rep,(rates t₀).1,(rates t₀).2.1,?_⟩
  intro t i ib d
  have height : F*H^4 ≤ C*Y^4 := calc
    _ = (F*E^4)*Y^4 := by dsimp only [H]; rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg (zero_le_one.trans y₁) _)
  have radius : 8*H ≤ C*Y := calc
    _ = (8*E)*Y := by dsimp only [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans y₁)
  obtain ⟨u,z⟩ := (rates t).2.2 i ib
  have cay : H ≤ C*Y := (le_mul_of_one_le_left H₀ (by norm_num : (1:ℝ) ≤ 8)).trans radius
  have ya : Y ≤ Y^4 := by simpa only [pow_one] using pow_le_pow_right₀ y₁ (by decide : 1 ≤ 4)
  have ampH := A_.trans (cay.trans (mul_le_mul_of_nonneg_left ya hC.le))
  exact ⟨spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right height (pow_nonneg hμ.le _)) radius u,
    spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right height (sq_nonneg μ)) radius z,
    spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right ampH (pow_nonneg hμ.le _))
      (R_.trans cay) (amplitude t i ib)⟩

end ChaplyginBlowup.Seed
