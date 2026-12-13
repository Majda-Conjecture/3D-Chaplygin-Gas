import ChaplyginBlowup.OuterSeedMassAtProfileFrequency
import ChaplyginBlowup.OuterSeedParentPhysicalRadius

/-! Spatial velocity of the actual finite expansion. One fast derivative of
the first packet costs no inverse frequency. All the other packets retain
at least one inverse frequency, even after that derivative. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

private theorem finite_graph_velocity_jacobian {N : ℕ} (hN : 1 ≤ N)
    {freq H μ L D : ℝ} (hf : 1 ≤ freq) (hH : 1 ≤ H) (hm : 0 ≤ μ)
    {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile} {z : SpaceTime} (dp : DifferentiableAt ℝ φ z)
    (cp : ‖fderiv ℝ φ z‖ ≤ H)
    (dv : ∀ j ∈ Finset.Icc 1 N, DifferentiableAt ℝ (V j) (phaseGraph freq φ z))
    (first : ‖fderiv ℝ (V 1) (phaseGraph freq φ z)‖ ≤ μ*L)
    (tail : ∀ j ∈ Finset.Icc 1 N, 2 ≤ j → ‖fderiv ℝ (V j) (phaseGraph freq φ z)‖ ≤ μ*D)
    (hD : 0 ≤ D) (large : ((Finset.Icc 1 N).card:ℝ)*D ≤ freq) :
    let u (p : SpaceTime) := ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ p)
    DifferentiableAt ℝ (fun y => (u (z.1,y)).fst) z.2 ∧
      ‖velocityJacobian (fun p => (u p).fst) z‖ ≤ μ*H*(L+1) := by
  classical
  intro u
  let s := Finset.Icc 1 N
  let J := (ContinuousLinearMap.id ℝ SpaceTime).prod (freq • fderiv ℝ φ z)
  let Q (j : ℕ) := (freq⁻¹)^j • (fderiv ℝ (V j) (phaseGraph freq φ z)).comp J
  have positive := zero_lt_one.trans_le hf
  have hH₀ := zero_le_one.trans hH
  have Jcap : ‖J‖ ≤ freq*H := by
    rw [show ‖J‖ = max ‖ContinuousLinearMap.id ℝ SpaceTime‖ ‖freq • fderiv ℝ φ z‖ from ContinuousLinearMap.opNorm_prod _ _]
    apply max_le
    · exact (ContinuousLinearMap.norm_id_le).trans (one_le_mul_of_one_le_of_one_le hf hH)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos positive]
      exact mul_le_mul_of_nonneg_left cp positive.le
  have grap : HasFDerivAt (phaseGraph freq φ) J z :=
    (hasFDerivAt_id z).prodMk (dp.hasFDerivAt.const_smul freq)
  have ds (j : ℕ) (hj : j ∈ s) : HasFDerivAt
      (fun p => (freq⁻¹)^j • V j (phaseGraph freq φ p)) (Q j) z := by
    simpa only [Pi.smul_def,Function.comp_def] using
      (((dv j hj).hasFDerivAt.comp z grap).const_smul ((freq⁻¹)^j))
  have du : HasFDerivAt u (∑ j ∈ s, Q j) z := HasFDerivAt.fun_sum ds
  have slice : HasFDerivAt (fun y : Space => (z.1,y))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have dx := du.fst.comp (f := fun y : Space => (z.1,y)) z.2 slice
  refine ⟨dx.differentiableAt,?_⟩
  have compcap : ‖velocityJacobian (fun p => (u p).fst) z‖ ≤ ‖∑ j ∈ s, Q j‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    change ‖fderiv ℝ ((fun x => (u x).1) ∘ (fun y : Space => (z.1,y))) z.2 y‖ ≤ _
    rw [dx.fderiv]
    change ‖((∑ j ∈ s, Q j) (0,y)).1‖ ≤ _
    exact (norm_fst_le _).trans (((∑ j ∈ s, Q j).le_opNorm (0,y)).trans_eq (by simp))
  have cap (j : ℕ) {A : ℝ} (ha : ‖fderiv ℝ (V j) (phaseGraph freq φ z)‖ ≤ μ*A) :
      ‖Q j‖ ≤ (freq⁻¹)^j*((μ*A)*(freq*H)) := by
    dsimp only [Q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr positive.le) _)]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (V j) _).opNorm_comp_le J).trans
      (mul_le_mul ha Jcap (norm_nonneg _) ((norm_nonneg _).trans ha)))
      (pow_nonneg (inv_nonneg.mpr positive.le) _)
  have one : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  have lead : ‖Q 1‖ ≤ μ*H*L := (cap 1 first).trans_eq (by rw [pow_one]; field_simp)
  have rest (j : ℕ) (hj : j ∈ s.erase 1) : ‖Q j‖ ≤ freq⁻¹*(μ*D*H) := by
    have g := Finset.mem_erase.mp hj
    have hj₂ : 2 ≤ j := by have := (Finset.mem_Icc.mp g.2).1; omega
    have pay := pow_le_pow_of_le_one (inv_nonneg.mpr positive.le) (inv_le_one_of_one_le₀ hf) hj₂
    exact (cap j (tail j g.2 hj₂)).trans ((mul_le_mul_of_nonneg_right pay (by positivity)).trans_eq
      (by field_simp))
  have costs : ((s.erase 1).card:ℝ)*D ≤ freq := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le)) hD).trans large
  have pay : ((s.erase 1).card:ℝ)/freq*D ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one positive]
    exact costs
  have total : ∑ j ∈ s.erase 1, ‖Q j‖ ≤ μ*H := calc
    _ ≤ ∑ _j ∈ s.erase 1, freq⁻¹*(μ*D*H) := Finset.sum_le_sum rest
    _ = (((s.erase 1).card:ℝ)/freq*D)*(μ*H) := by simp [div_eq_mul_inv]; ring
    _ ≤ 1*(μ*H) := mul_le_mul_of_nonneg_right pay (mul_nonneg hm hH₀)
    _ = _ := one_mul _
  apply compcap.trans ((norm_sum_le _ _).trans ?_)
  rw [← Finset.sum_erase_add _ _ one]
  linarith only [total,lead]

set_option maxHeartbeats 850000 in
/-- The radius exponent uses only the first packet's first-jet exponent.
The finite-order cutoff and all the higher profile costs enter only through
the frequency threshold. Both margins refer to the same finite physical field. -/
theorem PreparedFiniteSeedHistory.finite_velocity_weight_radius
    {d D C Cinv κmin speed A Q At Qt B Rn P r M Mt : ℝ}
    (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C) (hi : 0 ≤ Cinv) (hκ : 0 < κmin)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) (k₁ : ℕ) :
    ∃ Xmin Av : ℝ, 2 ≤ Xmin ∧ 1 ≤ Av ∧ ∀ N k : ℕ, 2 ≤ N → ∃ q : ℕ,
    ∀ {X τ μ freq aw : ℝ}, Xmin ≤ X → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 → X^q ≤ freq →
    |aw| ≤ (3:ℝ)/2 → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V support →
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    let R := μ⁻¹*X^(3*k₁+1)
    let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
    let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient aw R z.2⟫
    (∀ z ∈ O, ‖fderivWithin ℝ (V 1) Ω (phaseGraph freq φ z)‖ ≤ μ*X^k₁) →
    (∀ j ∈ Finset.Icc 1 N, ∀ z ∈ O, ∀ θ : ℝ, ‖V j (z,θ)‖ ≤ μ*X^k ∧
      ‖fderivWithin ℝ (V j) Ω (z,θ)‖ ≤ μ*X^k) →
    (∀ z ∈ O, ‖v z‖ ≤ Av*μ ∧ ‖velocityJacobian v z‖ ≤ (Av*μ)*X^k₁) ∧
    max (max 1 T) (2+speed*T) ≤ R ∧
    ∀ κ : ℝ, κmin ≤ κ →
      ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*
        ((cap*|aw|/2)*Real.sqrt T/R) ≤ 1/4 ∧
      Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*
        lpNorm (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨H,one,parents⟩ := PreparedFiniteSeedHistory.parent_phase_first_derivatives
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  obtain ⟨Hv,Dv,pv,dv,vel⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt
  let A₀ := max speed (max (1+Hv) (3*(Hv*Dv)+2*H))
  have As : speed ≤ A₀ := le_max_left _ _
  have Av : 1+Hv ≤ A₀ := (le_max_left _ _).trans (le_max_right _ _)
  have Ag : 3*(Hv*Dv)+2*H ≤ A₀ := (le_max_right _ _).trans (le_max_right _ _)
  have A1 : 1 ≤ A₀ := (le_add_of_nonneg_right pv.le).trans Av
  obtain ⟨Xmin,x2,radius⟩ := exists_seed_radius_at_physical_mach_power hd hD hC hi hκ
    (Real.exp_pos 1).le (zero_le_one.trans A1) k₁
  refine ⟨Xmin,A₀,x2,A1,?_⟩
  intro N k hN
  obtain ⟨p,mass⟩ := PreparedFiniteSeedHistory.mass_at_physical_profile_frequency
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := Rn) (P := P) hr hM hMt N k hN
  let n := ((Finset.Icc 1 N).card:ℝ)
  obtain ⟨q,large⟩ := (HasSeedScalePowerBound.const n).mul (HasSeedScalePowerBound.coordinate.pow k)
  refine ⟨max p q,?_⟩
  intro X τ μ freq aw hx ht t6 hm hu hf haw w φ m a P₂ V support data T S O Ω W U v c R cap β first jets
  have hx₂ := x2.trans hx
  have hx₁ := one_le_two.trans hx₂
  have Tpos : 0 < T := div_pos ht hm
  have f₁ : 1 ≤ freq := (one_le_pow₀ hx₁).trans hf
  have massData := mass hx₂ ht t6 hm hu ((pow_le_pow_right₀ hx₁ (le_max_left _ _)).trans hf) data jets
  have tailGate : n*X^k ≤ freq := (le_abs_self _).trans
    ((large X hx₂).trans ((pow_le_pow_right₀ hx₁ (le_max_right _ _)).trans hf))
  have sm := data
  obtain ⟨_,_,_,_,_,_,sw,sp,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,regular,_⟩ := sm
  have Oopen : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have subset : O ⊆ S := Set.prod_mono Ioo_subset_Icc_self (Subset.rfl)
  let parent (z : SpaceTime) := w.v z.1 z.2
  let corr (z : SpaceTime) := ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
  have rates := vel ht hm hu data
  have value (z : SpaceTime) (hz : z ∈ O) : ‖v z‖ ≤ A₀*μ := by
    have parentBound := rates ⟨z.1,Ioo_subset_Icc_self hz.1⟩ 0 le_rfl [] z.2
    have hbase : ‖parent z‖ ≤ Hv*μ := by simpa [parent,orderedDerivativeWithin,orderedDerivative] using parentBound
    have error : ‖(corr z).fst‖ ≤ μ/6 := (norm_fst_le _).trans
      (by simpa only [U,add_sub_cancel_left,corr] using (massData.1 z hz).1)
    change ‖parent z+(corr z).fst‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add hbase error).trans
      ((by linarith only [hm.le] : Hv*μ+μ/6 ≤ (1+Hv)*μ).trans (mul_le_mul_of_nonneg_right Av hm.le)))
  have grad (z : SpaceTime) (hz : z ∈ O) : ‖velocityJacobian v z‖ ≤ (A₀*μ)*X^k₁ := by
    have Snh := Filter.mem_of_superset (Oopen.mem_nhds hz) subset
    let e := phaseGraph freq φ z
    have Ωnh : Ω ∈ nhds e := prod_mem_nhds Snh Filter.univ_mem
    have dφ := (sp.contDiffAt Snh).differentiableAt (by simp)
    have phase := (parents ht hm hu data z (subset hz)).2.2
    rw [fderivWithin_of_mem_nhds Snh] at phase
    have df (j : ℕ) (hj : j ∈ Finset.Icc 1 N) := ((regular j hj).1.contDiffAt Ωnh).differentiableAt (by simp)
    have low := first z hz
    rw [fderivWithin_of_mem_nhds Ωnh] at low
    have high (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ‖fderiv ℝ (V j) e‖ ≤ μ*X^k := by
      have h := (jets j hj z hz (freq*φ z)).2
      change ‖fderivWithin ℝ (V j) Ω e‖ ≤ μ*X^k at h
      rwa [fderivWithin_of_mem_nhds Ωnh] at h
    have L1 := one_le_pow₀ (n := k₁) hx₁
    have L0 := zero_le_one.trans L1
    obtain ⟨deriv,pert⟩ := finite_graph_velocity_jacobian (one_le_two.trans hN) f₁ one hm.le
      dφ phase df low (fun j hj _ => high j hj) (pow_nonneg (zero_le_one.trans hx₁) k) tailGate
    have bg : ‖velocityJacobian parent z‖ ≤ (3*(Hv*Dv))*μ := by
      have single (i : Fin 3) : ‖velocityJacobian parent z (axis i)‖ ≤ (Hv*μ)*Dv := by
        have h := rates ⟨z.1,Ioo_subset_Icc_self hz.1⟩ 0 le_rfl [i] z.2
        simpa [parent,velocityJacobian,orderedDerivativeWithin,orderedDerivative,directional] using h
      exact (opNorm_le_sum_axis _).trans ((Finset.sum_le_sum (fun i _ => single i)).trans_eq (by simp; ring))
    have parentD : DifferentiableAt ℝ (fun y => parent (z.1,y)) z.2 := by
      exact ((sw.fst.contDiffAt Snh).differentiableAt (by simp)).comp (f := fun y : Space => (z.1,y)) z.2
        (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
    have eq : velocityJacobian v z = velocityJacobian parent z+velocityJacobian (fun y => (corr y).fst) z :=
      (parentD.hasFDerivAt.add deriv.hasFDerivAt).fderiv
    rw [eq]
    apply (norm_add_le _ _).trans ((add_le_add bg pert).trans ?_)
    have up := le_mul_of_one_le_right (show 0 ≤ (3*(Hv*Dv))*μ by positivity) L1
    have hup := mul_le_mul_of_nonneg_left L1 (mul_nonneg hm.le (zero_le_one.trans one))
    calc
      _ ≤ ((3*(Hv*Dv)+2*H)*μ)*X^k₁ := by nlinarith only [up,hup]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Ag hm.le) L0
  have paid := radius hx hm hu Tpos.le (div_le_div_of_nonneg_right t6 hm.le) haw
  have cone : 2+speed*T ≤ 2+A₀*(1+T) :=
    add_le_add le_rfl ((mul_le_mul_of_nonneg_right As Tpos.le).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans A1)))
  exact ⟨fun z hz => ⟨value z hz,grad z hz⟩,(max_le_max le_rfl cone).trans paid.1,fun κ hk =>
    paid.2 c v κ hk (ae_slab_of_forall_interior value) (ae_slab_of_forall_interior grad)
      (massData.2.1.trans A1) massData.2.2⟩

end ChaplyginBlowup.Seed
