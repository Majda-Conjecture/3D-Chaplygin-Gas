import ChaplyginBlowup.SeedActualFirstInputsMixedNorms
import ChaplyginBlowup.SeedFirstPairMeanSourceInputs
import ChaplyginBlowup.SeedPreparedMeanTransverseBudget
import ChaplyginBlowup.SeedPreparedMeanAllTimeStep
import ChaplyginBlowup.SeedFiniteProfileInitialTrace
import ChaplyginBlowup.SeedPreparedNormalAllTime

/-! All positive time orders of the zero-Cauchy mean in the actual second
layer. The finite history supplies its incoming profiles, the mean source,
and the very solution used in completing V₂. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_second_mean_all_time (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C : ℝ, ∃ k q : ℕ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
    1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 < N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let H := C*X^k
      (∀ (t : I) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
        let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        let v := μ^(if i = 0 then 1 else 2 : ℕ)*size
        ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size)) ∧
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U : SoundProfile) (J J' : Set Space),
        before 1 = V 1 ∧ before 2 = P₂ ∧ V 2 = (fun e => P₂ e+L e.1+(κ e,0)) ∧
        (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧ IsCompact J ∧ IsCompact J' ∧
        ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
        ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧
        EqOn F (fun z => -averageOf period (fun θ => profileKnownForce 2 (m z) before (z,θ)+
          (inner ℝ (m z) (before 2 (z,θ)).fst • (profileAngleDerivative (before 1) (z,θ)).fst,0)))
          (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∧
        (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧ EqOn (soundJetLinearizationWithin S W L) F S ∧
        (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
          SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H ∧
          SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
          SpatialGevreyL2 (fun x => (F (t,x)).fst) (H*μ^2) H ∧
          SpatialGevreyL2 (fun x => (F (t,x)).snd) (H*μ^3) H ∧
          (∀ j, 0 < j → j ≤ b+1 → SpatialGevreyL2
            (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ F) j (t,x)) (H*μ^3) H) ∧
          ∀ j, 0 < j → j ≤ b+1 → SpatialGevreyL2
            (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) j (t,x)) (H*μ^2) H) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,k,ht,hsmall,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_actualSeed_first_two_inputs_mixed_norms (b+1)
  obtain ⟨Hm,Rm,hNm,hRm,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨Cu,Cf,Pm,Ps,Bm,Pt,ds,dt,hCu,hCf,hPm,hPs,hBm,hPt,mean⟩ :=
    PreparedFiniteSeedHistory.mean_all_time_step 2 b (by decide) (speed := speed) (A := A) (Rv := Q)
      (At := At) (Rt := Qt) (Bn := B) (Rn := R) (Pn := P) ht hr hM hMt
  let u := ‖soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)‖+
    ‖soundFibreEquiv.toContinuousLinearMap.comp (inr ℝ Space ℝ)‖
  have u₀ : 0 ≤ u := by dsimp only [u]; positivity
  obtain ⟨D,p,hD,cost⟩ := mean_transverse_step_budget 2 ds dt u₀ hPm.le hPs.le
    (zero_le_one.trans hBm) hCf.le hPt.le hCu.le
  obtain ⟨F₀,f₀,meanForce⟩ := closedMeanSource_spatial_and_time 2 (by decide)
  obtain ⟨Fpos,fpos,forceTime⟩ := meanFibre_uniform_positive_time 2 (b+1) (by decide)
  let A₀ := 6+5*Pm+F₀+Fpos+Pm*(u*Cu)
  have product₀ := mul_nonneg hPm.le (mul_nonneg u₀ hCu.le)
  have a₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have coefs : 4 ≤ A₀ ∧ 5*Pm ≤ A₀ ∧ F₀ ≤ A₀ ∧ Fpos ≤ A₀ ∧ Pm*(u*Cu) ≤ A₀ := by
    dsimp only [A₀]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hPm,f₀,fpos,product₀]
  let c := 33+Hm+Rm
  let C := A₀*c^4+D*c^p
  let n := max (2*k*4) (2*k*p)
  have c₀ : 0 ≤ c := by dsimp only [c]; positivity
  have hc : 0 < C := by dsimp only [C,c]; positivity
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,n,k,ht,lt_min hsmall zero_lt_one,hs,hA,hQ,
    hAt,hQt,hB,hR,hP,hr,hM,hMt,hc,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  obtain ⟨w,φ,m,a,P₂,V,K,hist,silent,mix⟩ := choose X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN.le
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S W H
  refine ⟨mix,?_⟩
  have hu := leμ.trans (min_le_right _ _)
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
  have pay (v : ℝ) (v₀ : 0 ≤ v) (s : ℕ) (hcst : v*c^s ≤ C) (pow : 2*k*s ≤ n) : v*G^s ≤ H := calc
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
  have initial {n' : ℕ} {pre : ℕ → SoundProfile} (h : FiniteProfileConstruction T period W m ini n' pre) :
      n' = 2 → pre = ini := by
    cases h with
    | initialPair => intro; rfl
    | @next k' _ before' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have lower := before'.initial_pair_trace.1
      omega
  have befOne := (old 1 (by decide)).symm
  have befTwo : before 2 = P₂ := (congrFun (initial prev rfl) 2).trans ini2
  have form : V 2 = fun e => P₂ e+L e.1+(κ e,0) := by simpa only [befTwo] using second
  refine ⟨before,F,L,κ,U,J,J',befOne,befTwo,form,third,Jc,Jc',step,sF,sL,src,l0,k0,eq,?_⟩
  have ss := hist
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sP,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := ss
  have s1 := (regular 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have sm₁ : ContDiffOn ℝ ∞ (before 1) (S ×ˢ (univ : Set ℝ)) := befOne ▸ s1
  have sm₂ : ContDiffOn ℝ ∞ (before 2) (S ×ˢ (univ : Set ℝ)) := befTwo ▸ sP
  have input (t : I) (θ : ℝ) : MeanSourceTimeInputs T μ G G 2 (b+1) t m before θ :=
    first_pair_mean_source_inputs hT hX hμ.le hNm.le hRm.le k (b+1) m before t sm₁ sm₂
      (fun e => by rw [befOne]; exact silent e) (geom t) (fun i hi j l => by
        rw [befOne,befTwo]
        exact ⟨(mix t i hi j l).1,(mix t i hi j l).2.1⟩) θ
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
