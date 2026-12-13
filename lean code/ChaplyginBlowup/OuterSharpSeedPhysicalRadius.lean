import ChaplyginBlowup.OuterSeedMachParameters
import ChaplyginBlowup.OuterSeedRadialCorrection
import ChaplyginBlowup.OuterSeedNormalizedEnergyConstant
import ChaplyginBlowup.PreparedPacketCorrectionRadius

/-! The seed weight can be fixed from the low Mach bounds before either the
cutoff or the fast frequency is chosen (supplement, lines 5610–5628). -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Helmholtz Variational

private theorem lpNorm_top_le_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    {ν : Measure SpaceTime} {f : SpaceTime → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) : lpNorm f ⊤ ν ≤ B := by
  classical
  by_cases h : AEStronglyMeasurable f ν
  · simpa only [lpNorm,if_pos h,eLpNorm_exponent_top,ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hf)
  · simpa only [lpNorm,if_neg h] using hB

set_option maxHeartbeats 10000000 in
theorem exists_seed_radius_at_physical_mach_power
    {d D C Cinv κmin E A : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hi : 0 ≤ Cinv) (hκ : 0 < κmin) (hE : 0 ≤ E) (hA : 0 ≤ A) (k : ℕ) :
    ∃ Xmin : ℝ, 2 ≤ Xmin ∧ ∀ {X μ T a : ℝ}, Xmin ≤ X → 0 < μ → μ ≤ 1 →
      0 ≤ T → T ≤ 6/μ → |a| ≤ (3:ℝ)/2 →
      let R := μ⁻¹*X^(3*k+1)
      max (max 1 T) (2+A*(1+T)) ≤ R ∧
      ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (κ : ℝ),
        κmin ≤ κ → (∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ A*μ) →
        (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ (A*μ)*X^k) →
        T*lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T) ≤ A →
        Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ E →
        let cap := (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal+max (D^3) d⁻¹
        let β (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫
        ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v*
          ((cap*|a|/2)*Real.sqrt T/R) ≤ 1/4 ∧
        Cinv*T*lpNorm β ⊤ (slabVolume T)+Cinv^2*T^2*lpNorm
          (fun z => β z • velocityJacobian v z) ⊤ (slabVolume T) ≤ κ/4 := by
  obtain ⟨K,hK,energy⟩ := ManuscriptNewtonTrialLowGeometry.exists_sqrt_time_energy_bound hd hD hC hκ hE
  let B := 1+7*A
  let u := A+max (D^3) d⁻¹
  let D₀ := Cinv*(6*A)+Cinv^2*(6*A)^2
  let J₀ := 6*K*B^3*u
  let Xmin := max (max (6:ℝ) (2+7*A)) (max (4*J₀) (4*D₀/κmin))
  have B0 : 0 ≤ B := by dsimp only [B]; positivity
  have u0 : 0 ≤ u := add_nonneg hA ((pow_nonneg hD 3).trans (le_max_left _ _))
  have D0 : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have J0 : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  have six : (6:ℝ) ≤ Xmin := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨Xmin,(by norm_num : (2:ℝ) ≤ 6).trans six,?_⟩
  intro X μ T a hX hμ small hT hTime ha R
  let L := X^k
  let F := μ⁻¹*L^3
  have x1 : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 6).trans (six.trans hX)
  have L1 : 1 ≤ L := one_le_pow₀ x1
  have L0 := zero_le_one.trans L1
  have l3 := one_le_pow₀ L1 (n := 3)
  have inv1 : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ).mpr small
  have F1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le inv1 l3
  have F0 := zero_le_one.trans F1
  have invF : μ⁻¹ ≤ F := le_mul_of_one_le_right (inv_nonneg.mpr hμ.le) l3
  have LF : L ≤ F := (le_self_pow₀ L1 (by decide : (3:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (pow_nonneg L0 _) inv1)
  have form : R = X*F := by
    change μ⁻¹*X^(3*k+1) = X*(μ⁻¹*(X^k)^3)
    rw [pow_succ,show 3*k = k*3 from Nat.mul_comm _ _,pow_mul]
    ring
  have pay {b y : ℝ} (hb : 0 ≤ b) (hx : b ≤ X) (hy : y ≤ F) : b*y ≤ R := by
    rw [form]
    exact (mul_le_mul_of_nonneg_left hy hb).trans (mul_le_mul_of_nonneg_right hx F0)
  have boundT : T ≤ 6*μ⁻¹ := by simpa only [div_eq_mul_inv] using hTime
  have hR₁ : 1 ≤ R := by rw [form]; exact one_le_mul_of_one_le_of_one_le x1 F1
  have hTR : T ≤ R := boundT.trans (pay (by norm_num) (six.trans hX) invF)
  have cone : 2+A*(1+T) ≤ (2+7*A)*μ⁻¹ := by
    have h₂ := le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) inv1
    have h₁ := le_mul_of_one_le_right hA inv1
    have hₜ := mul_le_mul_of_nonneg_left boundT hA
    linarith only [h₂,h₁,hₜ]
  refine ⟨max_le (max_le hR₁ hTR) (cone.trans (pay (by positivity)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) invF)),?_⟩
  intro c v κ hk hv hDv hmass he cap β
  let V := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
  let Γ := lpNorm (relativeMassResidual (fun z => (c z)⁻¹) v) ⊤ (slabVolume T)
  have tμ : T*μ ≤ 6 := (le_div_iff₀ hμ).mp hTime
  have vcap : V ≤ (A*μ)*L := lpNorm_top_le_of_ae_bound (by positivity) hDv
  have tv : T*V ≤ 6*A*L := calc
    _ ≤ T*((A*μ)*L) := mul_le_mul_of_nonneg_left vcap hT
    _ = (T*μ)*(A*L) := by ring
    _ ≤ 6*(A*L) := mul_le_mul_of_nonneg_right tμ (mul_nonneg hA L0)
    _ = _ := by ring
  have Lbig : 1+T*(V+Γ) ≤ B*L := by
    dsimp only [B]
    linarith only [L1,tv,hmass,le_mul_of_one_le_right hA L1]
  have Ebound := energy hT hk c v he
  have eb : ManuscriptNewtonTrialLowGeometry.energyConstant T d D C κ c v ≤
      K*Real.sqrt T*(B*L)^3 :=
    Ebound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by have hv₀ : 0 ≤ V := lpNorm_nonneg; have hg₀ : 0 ≤ Γ := lpNorm_nonneg; change 0 ≤ 1+T*(V+Γ); positivity)
      Lbig 3) (mul_nonneg hK.le (Real.sqrt_nonneg _)))
  have Vtop : (eLpNorm v ⊤ ((timeMeasure T).prod (volume : Measure Space))).toReal ≤ A*μ := by
    rw [← slabVolume_eq_prod,eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hv)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hA hμ.le))
  have cap0 : 0 ≤ cap := add_nonneg ENNReal.toReal_nonneg ((pow_nonneg hD 3).trans (le_max_left _ _))
  have cu : cap ≤ u := add_le_add (Vtop.trans (mul_le_of_le_one_right hA small)) le_rfl
  have ca : cap*|a|/2 ≤ u := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact mul_le_mul cu (ha.trans (by norm_num)) (abs_nonneg _) u0
  have rp := zero_lt_one.trans_le hR₁
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ rp).mpr
    have hJR : (4*J₀)*F ≤ R := pay (by positivity) ((le_max_left _ _).trans ((le_max_right _ _).trans hX)) le_rfl
    have hscalar : (K*Real.sqrt T*(B*L)^3)*(u*Real.sqrt T) ≤ J₀*F := calc
      _ = (K*B^3*u*L^3)*(Real.sqrt T*Real.sqrt T) := by ring
      _ = (K*B^3*u*L^3)*T := by rw [Real.mul_self_sqrt hT]
      _ ≤ (K*B^3*u*L^3)*(6*μ⁻¹) := mul_le_mul_of_nonneg_left boundT (by positivity)
      _ = _ := by dsimp only [J₀,F]; ring
    have hmult := mul_le_mul eb (mul_le_mul_of_nonneg_right ca (Real.sqrt_nonneg T))
      (mul_nonneg (div_nonneg (mul_nonneg cap0 (abs_nonneg a)) (by norm_num)) (Real.sqrt_nonneg T))
      (by positivity : 0 ≤ K*Real.sqrt T*(B*L)^3)
    linarith only [hmult.trans hscalar,hJR]
  · have hDR : (4*D₀/κmin)*L ≤ R := pay (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hX)) LF
    have Dpay : D₀*L/R ≤ κ/4 := by
      apply (div_le_iff₀ rp).mpr
      have old : (4*D₀*L)/κmin ≤ R := (show (4*D₀*L)/κmin = (4*D₀/κmin)*L by ring).le.trans hDR
      have d := (div_le_iff₀ hκ).mp old
      linarith only [d,mul_le_mul_of_nonneg_right hk rp.le]
    have am : |a|/2 ≤ 1 := by linarith only [ha]
    have vm : T*(A*μ) ≤ 6*A := by
      have bound := mul_le_mul_of_nonneg_left tμ hA
      linarith only [bound]
    have vm0 := mul_nonneg hT (mul_nonneg hA hμ.le)
    have d : Cinv*(T*(A*μ))+Cinv^2*(T*(A*μ))^2*L ≤ D₀*L := by
      dsimp only [D₀]
      calc
        _ ≤ (Cinv*(6*A))*L+Cinv^2*(6*A)^2*L := add_le_add
          ((mul_le_mul_of_nonneg_left vm hi).trans (le_mul_of_one_le_right (by positivity) L1))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vm0 vm 2) (sq_nonneg _)) L0)
        _ = _ := by ring
    apply preparedPacketCorrectionRadius_drift_bound hT hi rp (mul_nonneg hA hμ.le)
      (mul_nonneg (mul_nonneg hA hμ.le) L0) v hv hDv
    calc
      _ = (|a|/2)*(Cinv*(T*(A*μ))+Cinv^2*(T*(A*μ))^2*L)/R := by ring
      _ ≤ D₀*L/R := div_le_div_of_nonneg_right ((mul_le_of_le_one_left (by positivity) am).trans d) rp.le
      _ ≤ _ := Dpay

end ChaplyginBlowup.Seed

namespace ChaplyginBlowup.Seed
open Acoustic
open scoped Topology

/-- The same radius μ⁻¹ X^(3k+1) fits the scale chosen before Mach, using
the original cutoff to pay both the physical weight and its radial moments. -/
theorem eventually_seed_correction_at_sharp_radius {s η Cq : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (hCq : 0 ≤ Cq) (k q : ℕ) (cost : ℕ → ℝ) (xmin : ℝ) :
    let Rm := s+11+s/η
    ∃ (N : ℕ) (L Dμ : ℝ), 2 ≤ N ∧ 1 ≤ L ∧ 10*(cost N+q+100) < L ∧
      Dμ = Rm*L ∧ 1506 < Dμ ∧ s/Rm < η/(1+η) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/Dμ)
        let freq := X^L
        let G := 1+(1+Rm)*L*Real.log X
        let R := μ⁻¹*X^(3*k+1)
        let err := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
        max 2 xmin ≤ X ∧ 1 ≤ freq ∧ freq = μ^(-1/Rm) ∧ μ = freq^(-Rm) ∧
        1 ≤ G ∧ Real.log freq ≤ G ∧ Cq*G ≤ (N:ℝ)*Real.log freq ∧
        R*err ≤ μ^2*freq⁻¹ ∧ ∀ {T a : ℝ}, 0 ≤ T → T ≤ R → 1 < a →
          let B := (3*err) • radialPowerEnvelope a R
          IntegrableOn B (Ioi 0) ∧
          (∫ r in Ioi (0:ℝ), B r)+T^(3/4:ℝ)*(eLpNorm B 4 (volume.restrict (Ioi (0:ℝ)))).toReal ≤
            3*((1+(a-1)⁻¹)+(1+(4*a-1)⁻¹)^(1/4:ℝ))*(μ^2*freq⁻¹) := by
  intro Rm
  let n := 3*k+1
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  let d := (n:ℝ)+1
  have hd : 0 ≤ d := add_nonneg hn zero_le_one
  obtain ⟨N,L,Dμ,hN,hL,gate,scaled,big,ratio,scales⟩ :=
    eventually_seed_correction_at_chosen_scales hs hη hCq hd q (fun n => max (cost n) 0)
  have hc : cost N ≤ max (cost N) 0 := le_max_left _ _
  have hc₀ : 0 ≤ max (cost N) 0 := le_max_right _ _
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have l1 : 1 ≤ L := by linarith only [gate,hc₀,hq]
  refine ⟨N,L,Dμ,hN,l1,by linarith only [gate,hc],scaled,big,ratio,?_⟩
  have dp : 0 < Dμ := by linarith only [big]
  have hx := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) dp)
  have rm0 : 0 ≤ Rm := by dsimp only [Rm]; positivity
  filter_upwards [scales,hx.eventually (Filter.eventually_ge_atTop xmin),self_mem_nhdsWithin] with μ values bx hm
  intro X freq G R err
  have hμ : 0 < μ := hm
  obtain ⟨x2,f1,xf,back,hG,hlog,hNcost,pay⟩ := values
  have x1 : 1 ≤ X := one_le_two.trans x2
  have f0 := zero_lt_one.trans_le f1
  have leFreq : X ≤ freq := by
    calc
      X = X^(1:ℝ) := (Real.rpow_one X).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le x1 l1
  have invMach : μ⁻¹ = freq^Rm := by rw [back,Real.rpow_neg f0.le,inv_inv]
  have exponent : Rm+(n:ℝ) ≤ d*(1+Rm) := by
    dsimp only [d]
    linarith only [mul_nonneg hn rm0]
  have upper : R ≤ freq^(d*(1+Rm)) := calc
    _ = freq^Rm*X^n := by change μ⁻¹*X^n = _; rw [invMach]
    _ ≤ freq^Rm*freq^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans x1) leFreq n)
      (Real.rpow_nonneg f0.le _)
    _ = freq^(Rm+(n:ℝ)) := by rw [Real.rpow_add f0 Rm (n:ℝ),Real.rpow_natCast freq n]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le f1 exponent
  have paid := pay R upper
  refine ⟨max_le x2 bx,f1,xf,back,hG,hlog,hNcost,paid,?_⟩
  intro T a hT hTR ha
  exact outer_seed_radial_correction_moments ha hT
    (mul_pos (inv_pos.mpr hμ) (pow_pos (zero_lt_one.trans_le x1) _)) hTR (Real.exp_nonneg _) paid

end ChaplyginBlowup.Seed
