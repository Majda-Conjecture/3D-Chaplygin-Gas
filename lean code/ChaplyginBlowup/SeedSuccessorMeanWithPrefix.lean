import ChaplyginBlowup.SeedMeanInputsOnSuccessorPrefix
import ChaplyginBlowup.SeedPreparedMeanAllTimeStep
import ChaplyginBlowup.SeedPreparedMeanTransverseBudget
import ChaplyginBlowup.SeedPreparedNormalAllTime

/-! For every completed index n, the actual incoming velocity and the
completed fields through n determine the inputs to the mean equation at n+1.
The zero-data mean and its force below are taken from the same finite
history. The scale exponent is chosen before the time slab and Mach number. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.successor_mean_with_prefix (b n k : ℕ) (hn : 2 ≤ n)
    {τ₀ speed A Q At Qt B R P r M Mt : ℝ}
    (ht : 0 < τ₀) (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, n+1 < N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let size (j : ℕ) (l : List (Fin 3)) := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    ∀ (old : ℕ → SoundProfile) (L₀ : SpaceTime → SoundState) (κ₀ : SpaceTime × ℝ → Space)
      (U₀ : SoundProfile) {K₀ K₁ : Set Space},
    ClosedProfileStepEquations T period n W L₀ m old κ₀ U₀ K₀ K₁ →
    (∀ x θ, κ₀ ((0,x),θ) = 0) →
    (∀ j, 1 ≤ j → j < n → old j = V j) → V n = (fun e => old n e+L₀ e.1+(κ₀ e,0)) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ (t : I) i, i ≤ b+1 → ∀ j l,
      ProfileMixedBounds (profileMixedJet T (fun e => (V p e).fst) t i j l)
        (μ^(if i=0 then 1 else 2 : ℕ)*size j l)) →
    (∀ (t : I) i, i ≤ b+1 → ∀ j l, ProfileMixedBounds (profileMixedJet T (fun e => (U₀ e).fst) t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*size j l)) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ (t : I) i, i ≤ b+1 → ∀ l y,
      ‖profileMixedJet T (fun e => (V p e).snd) t i 0 l y‖ ≤ μ^2*size 0 l) →
    (∀ p, 1 ≤ p → p ≤ n → ∀ (t : I) i, i ≤ b+1 → ∀ j l, 0 < j+l.length →
      ProfileMixedBounds (profileMixedJet T (fun e => (V p e).snd) t i j l) (μ^2*size j l)) →
    let H := C*X^d
    ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U : SoundProfile) (J J' : Set Space),
      (∃ ini : ℕ → SoundProfile,
        ini 1 = (fun e => (profile (angularWidth X) e.2 • a e.1,0)) ∧ ini 2 = P₂ ∧
        FiniteProfileConstruction T period W m ini N V ∧
        FiniteProfileConstruction T period W m ini (n+1) before ∧
        (∀ j < n+1, V j = before j) ∧
        (∀ j ∈ Finset.Icc 1 (n+1), ContDiffOn ℝ ∞ (before j) Ω) ∧
        ∀ t ∈ I, ∀ x ∉ J, F (t,x) = 0 ∧ L (t,x) = 0) ∧
      (∀ j, 1 ≤ j → j ≤ n → before j = V j) ∧ EqOn U₀ (before (n+1)) Ω ∧
      V (n+1) = (fun e => before (n+1) e+L e.1+(κ e,0)) ∧
      (∀ x θ, V (n+1+1) ((0,x),θ) = U ((0,x),θ)) ∧ IsCompact J ∧ IsCompact J' ∧
      ClosedProfileStepEquations T period (n+1) W L m before κ U J J' ∧
      ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧
      EqOn F (fun z => -averageOf period (fun θ => profileKnownForce (n+1) (m z) before (z,θ)+
        (⟪m z,(before (n+1) (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0)))
        (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∧
      (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧ EqOn (soundJetLinearizationWithin S W L) F S ∧
      ∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
        SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H ∧
        SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
        SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H ∧
        SpatialGevreyL2 (fun x => (F (t,x)).snd) (H*μ^3) H ∧
        (∀ j, 0 < j → j ≤ b+1 → SpatialGevreyL2
          (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) j (t,x)) (H*μ^3) H) ∧
        ∀ j, 0 < j → j ≤ b+1 → SpatialGevreyL2
          (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) j (t,x)) (H*μ^2) H := by
  obtain ⟨Hm,Rm,hNm,hRm,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨Cu,Cf,Pm,Ps,Bm,Pt,ds,dt,hCu,hCf,hPm,hPs,hBm,hPt,mean⟩ :=
    PreparedFiniteSeedHistory.mean_all_time_step (n+1) b (by omega) (speed := speed) (A := A) (Rv := Q)
      (At := At) (Rt := Qt) (Bn := B) (Rn := R) (Pn := P) ht hr hM hMt
  let u := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
    ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
  have u₀ : 0 ≤ u := by dsimp only [u]; positivity
  obtain ⟨D,p,hD,cost⟩ := mean_transverse_step_budget (n+1) ds dt u₀ hPm.le hPs.le
    (zero_le_one.trans hBm) hCf.le hPt.le hCu.le
  obtain ⟨F₀,f₀,meanForce⟩ := closedMeanSource_spatial_and_time (n+1) (by omega)
  obtain ⟨Fpos,fpos,forceTime⟩ := meanFibre_uniform_positive_time (n+1) (b+1) (by omega)
  let A₀ := 6+5*Pm+F₀+Fpos+Pm*(u*Cu)
  have product₀ := mul_nonneg hPm.le (mul_nonneg u₀ hCu.le)
  have a₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have coefs : 4 ≤ A₀ ∧ 5*Pm ≤ A₀ ∧ F₀ ≤ A₀ ∧ Fpos ≤ A₀ ∧ Pm*(u*Cu) ≤ A₀ := by
    dsimp only [A₀]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hPm,f₀,fpos,product₀]
  let c := 33+Hm+Rm
  let C := A₀*c^4+D*c^p
  let d := max (2*k*4) (2*k*p)
  have c₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hc : 0 < C := by dsimp only [C,c]; positivity
  refine ⟨C,d,hc,?_⟩
  intro X hX τ μ hτ leτ hμ hu N hN w φ m a P₂ V K hist T I S Ω W size older L₀ κ₀ U₀ K₀ K₁ oldStep z₀ agrees shape vel incoming value diff H
  have hT : 0 < T := div_pos hτ hμ
  let D₀ := X^k
  let G := 1+Hm+Rm+16*D₀^2+16*D₀
  have x₁ := one_le_two.trans hX
  have d₁ : 1 ≤ D₀ := one_le_pow₀ x₁
  have d₀ := zero_le_one.trans d₁
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [hNm,hRm,d₀,sq_nonneg D₀]
  have g₀ := zero_le_one.trans hG
  have pow2 : X^(2*k) = D₀^2 := by dsimp only [D₀]; rw [Nat.mul_comm,pow_mul]
  have cap : G ≤ c*X^(2*k) := by
    rw [pow2]
    have d2 := one_le_pow₀ d₁ (n := 2)
    have d2' : D₀ ≤ D₀^2 := by simpa only [pow_one] using pow_le_pow_right₀ d₁ (by decide : 1 ≤ 2)
    dsimp only [G,c]
    nlinarith only [d2,d2',mul_le_mul_of_nonneg_left d2 hNm.le,mul_le_mul_of_nonneg_left d2 hRm.le]
  have pay (v : ℝ) (v₀ : 0 ≤ v) (s : ℕ) (hcst : v*c^s ≤ C) (pow : 2*k*s ≤ d) : v*G^s ≤ H := calc
    _ ≤ v*(c*X^(2*k))^s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g₀ cap _) v₀
    _ = (v*c^s)*X^(2*k*s) := by rw [mul_pow,pow_mul]; ring
    _ ≤ _ := mul_le_mul hcst (pow_le_pow_right₀ x₁ pow) (pow_nonneg (zero_le_one.trans x₁) _) hc.le
  have xCap := pay A₀ a₀.le 4 (le_add_of_nonneg_right (mul_nonneg hD.le (pow_nonneg c₀ _))) (le_max_left _ _)
  have yCap := pay D hD.le p (le_add_of_nonneg_left (mul_nonneg a₀.le (pow_nonneg c₀ _))) (le_max_right _ _)
  have pay₀ {v : ℝ} {j : ℕ} (h : v ≤ A₀) (hj : j ≤ 4) : v*G^j ≤ H :=
    (mul_le_mul h (pow_le_pow_right₀ hG hj) (pow_nonneg g₀ _) a₀.le).trans xCap
  have radius : 2*(2*G) ≤ H := by
    convert pay₀ coefs.1 (by decide : 1 ≤ 4) using 1
    ring
  obtain ⟨R₀,C₀,C₁,Cs,Rs,Dt,Rt,h₀,hC₀,hC₁,hCs,hRs,hDt,hRt,qc,c₀,c₁,sc,rs,tc,rt,make⟩ :=
    mean hG (zero_lt_one.trans_le hG)
  have charges := cost hG h₀.le hC₀ hC₁ qc c₀ c₁
  have Rcap : R₀ ≤ H := calc
    R₀ ≤ Pm*(1+2*(2*G)) := qc
    _ ≤ Pm*(5*G) := mul_le_mul_of_nonneg_left (by linarith only [hG]) hPm.le
    _ = (5*Pm)*G^1 := by ring
    _ ≤ H := pay₀ coefs.2.1 (by decide)
  have Ccap := c₀.trans (show Pm*(u*(Cu*G^3)) ≤ H by
    rw [← mul_assoc,← mul_assoc]; exact pay₀ (by simpa only [mul_assoc] using coefs.2.2.2.2) (by decide))
  have geom := normal hτ hμ hu hist
  obtain ⟨ini,before,F,L,κ,U,J,J',ini1,ini2,k0,full,prev,old,second,third,Jc,Jc',step,sF,sL,l0,eq,src,reg,off,run⟩ :=
    make hτ leτ hμ hu N hN w φ m a P₂ V K hist
  have prior (j : ℕ) (_ : 1 ≤ j) (hi : j ≤ n) : before j = V j := (old j (by omega)).symm
  have same := hist.next_incoming_on_its_prefix hX hτ hμ hn older L₀ κ₀ U₀ ini before oldStep z₀ agrees shape prev prior
  refine ⟨before,F,L,κ,U,J,J',⟨ini,ini1,ini2,full,prev,old,reg,off⟩,prior,same,second,third,
    Jc,Jc',step,sF,sL,src,l0,k0,eq,?_⟩
  have input (t : I) (θ : ℝ) : MeanSourceTimeInputs T μ G G (n+1) (b+1) t m before θ :=
    mean_source_inputs_on_successor_prefix hT hX hμ.le hNm.le hRm.le k (b+1) n (by omega) m V before U₀ t
      prior same (fun j hj htop => reg j (Finset.mem_Icc.mpr ⟨hj,htop⟩)) (geom t)
      (fun j hj htop => vel j hj htop t) (incoming t) (fun j hj htop => value j hj htop t)
      (fun j hj htop => diff j hj htop t) θ
  have hm : ContDiffOn ℝ ∞ m S := hist.2.2.2.2.2.2.2.2.1
  have bounds := run (fun t θ _ => input t θ)
  have actual := meanForce hG hT period_pos g₀ hμ.le hu (b+1) m before F J Jc sF
    (fun t ht x hx => (off t ht x hx).1) hm reg src (fun t θ _ => input t θ)
  intro t
  obtain ⟨_,meanL,meanG,meanS,time⟩ := bounds t
  have high := forceTime hG hT period_pos g₀ hμ.le hu t m before F sF hm reg src (fun θ _ => input t θ)
  have payF := pay₀ coefs.2.2.1 (by decide : 3 ≤ 4)
  have payFpos := pay₀ coefs.2.2.2.1 (le_refl 4)
  have Sbudget := sc.trans (charges.1.trans yCap)
  have Sradius := rs.trans (charges.1.trans yCap)
  have Tbudget := tc.trans (charges.2.trans yCap)
  have Tradius := rt.trans (charges.2.trans yCap)
  exact ⟨spatialGevreyL2_mono (mul_nonneg hC₀ hμ.le) h₀.le (mul_le_mul_of_nonneg_right Ccap hμ.le) Rcap meanL,
    spatialGevreyL2_mono (by positivity) (zero_le_one.trans hRs) (mul_le_mul_of_nonneg_right Sbudget (sq_nonneg μ)) Sradius meanG,
    spatialGevreySup_mono (by positivity) (zero_le_one.trans hRs) (mul_le_mul_of_nonneg_right Sbudget (sq_nonneg μ)) Sradius meanS,
    spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right payF (sq_nonneg μ)) radius (actual t).1,
    spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right payF (pow_nonneg hμ.le _)) radius (actual t).2.1,
    fun j hj hjb => spatialGevreyL2_mono (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right payFpos (pow_nonneg hμ.le _)) radius (high j hj hjb),
    fun j hj hjb => spatialGevreyL2_mono (by positivity) hRt.le
      (mul_le_mul_of_nonneg_right Tbudget (sq_nonneg μ)) Tradius (time j hj hjb)⟩

end ChaplyginBlowup.Seed
