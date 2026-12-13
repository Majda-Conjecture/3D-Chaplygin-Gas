import ChaplyginBlowup.SeedTransverseMeanFieldsFromProfiles
import ChaplyginBlowup.SeedPreparedIncomingGeometryMixedRates
import ChaplyginBlowup.SeedActualSecondMeanAllTime

/-! Read the incoming geometry, the actual mean force, and the fast term
of the very zero-Cauchy mean used to complete the second layer. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_actualSeed_second_transverse_mean_fields (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C Hn Rn G D : ℝ, ∃ k q : ℕ,
      0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧ 0 < Hn ∧ 0 < Rn ∧ 0 < G ∧ 0 < D ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 < N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K ∧
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
      let H := C*X^k
      let Xq := X^q
      let Rg := max D (4*Xq)
      let Rm := max Rn H
      let Rf := max Rm (4*Xq)
      let d (i : ℕ) := List.replicate i ((1,0):SpaceTime)
      let α (j : ℕ) := List.replicate j ((0,1):SpaceTime × ℝ)
      let cost (j : ℕ) := Xq*(4*Xq)^j*(j.factorial:ℝ)^2
      let π := WithLp.sndL 2 ℝ ℝ Space
      let I₁ := innerSL ℝ (E := Space)
      let P₁ := (lsmul ℝ ℝ (E := Space)).flip
      let geo := transverseIncomingGeometry (velocityJacobian (fun z => (W z).fst)) (fun z => (W z).snd) P₂
      (∀ (t : I) i, i ≤ b+1 → ∀ j (l : List (Fin 3)),
        let size := X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
        let v := μ^(if i = 0 then 1 else 2 : ℕ)*size
        ProfileMixedBounds (profileMixedJet T (fun e => (V 1 e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).fst) t i j l) v ∧
        ProfileMixedBounds (profileMixedJet T (fun e => (P₂ e).snd) t i j l) (μ^2*size)) ∧
      (∀ (t : I) i, i ≤ b+1 → SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) m (t,x))
        (Hn*μ^(if i = 0 then 0 else 1 : ℕ)) Rn) ∧
      ∃ (before : ℕ → SoundProfile) (F L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
        (U : SoundProfile) (J J' : Set Space),
        before 1 = V 1 ∧ before 2 = P₂ ∧ V 2 = (fun e => P₂ e+L e.1+(κ e,0)) ∧
        (∀ x θ, V 3 ((0,x),θ) = U ((0,x),θ)) ∧
        IsCompact J ∧ IsCompact J' ∧ ClosedProfileStepEquations T period 2 W L m before κ U J J' ∧
        ContDiffOn ℝ ∞ F S ∧ ContDiffOn ℝ ∞ L S ∧
        EqOn F (fun z => -averageOf period (fun θ => profileKnownForce 2 (m z) before (z,θ)+
          (⟪m z,(before 2 (z,θ)).fst⟫_ℝ • (profileAngleDerivative (before 1) (z,θ)).fst,0)))
          (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ∧
        (∀ x, L (0,x) = 0) ∧ (∀ x θ, κ ((0,x),θ) = 0) ∧ EqOn (soundJetLinearizationWithin S W L) F S ∧
        (∀ t : I, SpatialGevreyL2 (fun x => soundFibreEquiv (L (t,x))) (H*μ) H ∧
          SpatialGevreyL2 (gradient (fun x => (L (t,x)).snd)) (H*μ^2) H ∧
          SpatialGevreySup (fun x => (L (t,x)).snd) (H*μ^2) H ∧
          ∀ i, 0 < i → i ≤ b+1 → SpatialGevreyL2
            (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*μ^2) H) ∧
        let meanFast (e : SpaceTime × ℝ) := ⟪m e.1,(L e.1).fst⟫_ℝ • ((fderivWithin ℝ (before 1) Ω e) (0,1)).fst
        ∀ (t : I) i, i ≤ b+1 → ∀ j θ,
          let read (g : SpaceTime × ℝ → Space) (x : Space) := orderedDerivativeWithin S (d i)
            (fun z => orderedDerivativeWithin Ω (α j) g (z,θ)) (t,x)
          SpatialGevreyL2 (read geo) (G*(1+Rg)*cost j*μ^2) (8*Rg) ∧
          SpatialGevreyL2 (read (fun e => (F e.1).fst)) (if j=0 then ((1+‖π‖)*H)*μ^2 else 0) H ∧
          SpatialGevreyL2 (read meanFast) (((2:ℝ)^i*(‖P₁‖*cost (j+1)*((2:ℝ)^i*(‖I₁‖*Hn*(‖π‖*H)))))*μ^2)
            (2*(2*Rf)) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,k,q,ht,hm,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,select⟩ :=
    exists_actualSeed_second_mean_all_time b
  obtain ⟨Hn,Rn,hn,rn,normal⟩ := PreparedFiniteSeedHistory.normal_time_grades (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨G,D,hG,hD,geometry⟩ := PreparedFiniteSeedHistory.incoming_geometry_from_profile_rates (b+1)
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,Hn,Rn,G,D,k,q,ht,lt_min hm zero_lt_one,hs,
    hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,hn,rn,hG,hD,?_⟩
  intro X hX τ μ hτ leτ hμ leμ N hN
  have hu := leμ.trans (min_le_right _ _)
  obtain ⟨w,φ,m,a,P₂,V,K,hist,mix,before,F,L,κ,U,J,J',bef1,bef2,form,third,cJ,cJ',step,sF,sL,src,l0,k0,eq,rates⟩ :=
    select X hX hτ leτ hμ (leμ.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,K,hist,?_⟩
  intro T I S Ω W H Xq Rg Rm Rf d α cost π I₁ P₁ geo
  have hT : 0 < T := div_pos hτ hμ
  have x₀ := (zero_lt_two.trans_le hX).le
  have hH : 0 ≤ H := mul_nonneg hC.le (pow_nonneg x₀ _)
  have hRm : 0 ≤ Rm := rn.le.trans (le_max_left _ _)
  have coeff := normal hτ hμ hu hist
  have mk := geometry hX hτ hμ hu hist
  obtain ⟨_,_,_,_,_,_,_,_,sm,_,_,_,_,_,_,sP,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := hist
  have s1 := (regular 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have geometry₂ := mk P₂ q sP (fun t i hi j l => (mix t i hi j l).2)
  refine ⟨mix,coeff,before,F,L,κ,U,J,J',bef1,bef2,form,third,cJ,cJ',step,sF,sL,src,l0,k0,eq,?_,?_⟩
  · intro t
    obtain ⟨lo,grad,sup,_,_,_,higher⟩ := rates t
    exact ⟨lo,grad,sup,higher⟩
  intro meanFast t i hi j θ read
  obtain ⟨mL,_,_,fL,_,ft,ltime⟩ := rates t
  have weak : μ^2 ≤ μ := by simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  have wc : H ≤ (1+‖π‖)*H := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_add_of_nonneg_right π.opNorm_nonneg : 1 ≤ 1+‖π‖) hH
  have force : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => (F z).fst) (t,x))
      (((1+‖π‖)*H)*μ^2) H := by
    cases i with
    | zero => exact spatialGevreyL2_mono (by positivity) hH (mul_le_mul_of_nonneg_right wc (sq_nonneg μ)) le_rfl fL
    | succ k =>
      have kpos := Nat.succ_pos k
      have jr := mean_velocity_physical_time_grade hT t (k+1) F sF (ft (k+1) kpos hi)
      have weak₃ : μ^3 ≤ μ^2 := by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left hu (sq_nonneg μ)
      have pay : ‖π‖*(H*μ^3) ≤ ((1+‖π‖)*H)*μ^2 := calc
        _ = (‖π‖*H)*μ^3 := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH)
          weak₃ (pow_nonneg hμ.le _) (mul_nonneg (by positivity) hH)
      exact spatialGevreyL2_mono (by positivity) hH pay le_rfl jr
  refine ⟨geometry₂ t i hi j θ,mean_force_constant_angle_grade hT t i j θ _ sF.fst force,?_⟩
  change SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) (fun z => orderedDerivativeWithin Ω (α j)
    (fun e => ⟪m e.1,(L e.1).fst⟫_ℝ • ((fderivWithin ℝ (before 1) Ω e) (0,1)).fst) (z,θ)) (t,x)) _ _
  rw [bef1]
  apply mean_fast_from_physical_profiles hT x₀ hμ.le hu hH hn.le hRm t i j q θ m L (V 1) sm sL s1
  intro k' hk
  have kb := hk.trans hi
  have nr := coeff t k' kb
  have capped := pow_le_one₀ hμ.le hu (n := if k' = 0 then 0 else 1)
  have normalBound : Hn*μ^(if k' = 0 then 0 else 1 : ℕ) ≤ Hn := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left capped hn.le
  refine ⟨spatialGevreySup_mono (mul_nonneg hn.le (pow_nonneg hμ.le _)) rn.le normalBound (le_max_left _ _) nr,?_,
    fun l => (mix t k' kb (j+1) l).1⟩
  cases k' with
  | zero => exact spatialGevreyL2_mono (mul_nonneg hH hμ.le) hH le_rfl (le_max_right _ _) mL
  | succ n =>
    exact spatialGevreyL2_mono (mul_nonneg hH (sq_nonneg μ)) hH (mul_le_mul_of_nonneg_left weak hH)
      (le_max_right _ _) (ltime (n+1) (Nat.succ_pos n) kb)

end ChaplyginBlowup.Seed
