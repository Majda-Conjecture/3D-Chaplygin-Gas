import ChaplyginBlowup.OuterSeedFirstRayNormalInverseClass
import ChaplyginBlowup.OuterSeedFirstRayLagrangianTime

/-! The finite profile recurrence receives a common derivative class
for its actual parent, particle maps, normal, and inverse phase symbol. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 14000000 in
/-- All finite coefficient arrays use the same exact parent and the
same ray. The common logarithmic constant precedes the Mach number. -/
theorem exists_first_ray_finite_profile_coefficient_class (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => u.v z.1 z.2)),
      1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let v (z : SpaceTime) := u.v z.1 z.2
      let c (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
      let W (z : SpaceTime) : SoundState := (v z,c z)
      let X (z : SpaceTime) := ray.maps z.1 z.2
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let inv (z : SpaceTime) := (⟪normal z,normal z⟫:ℝ)⁻¹
      WeightedSeedStateClass u T (5/4) R B → ContDiffOn ℝ ∞ W (I ×ˢ (univ : Set Space)) →
      ∃ H r A L : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ 1 ≤ L ∧
        Real.log H+Real.log r+A+Real.log L ≤ C*(1+Real.log (1+T)+Real.log K+B) ∧
        let budget j := H*profileTimeFactor L j
        ProfileTotalJetBound T v N 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T c (N+1) 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T (soundFibreEquiv ∘ W) (N+1) 0 A r (fun _ => H) ∧
        ProfileTotalJetBound T normal (N+1) 0 A r budget ∧
        ProfileTotalJetBound T inv (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (velocityJacobian X) (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) (N+1) 0 A r budget ∧
        ProfileTotalJetBound T (v ∘ flowLift X) (N+1) 0 A r budget := by
  obtain ⟨Cn,hCn,normalData⟩ := exists_first_ray_normal_inverse_finite_time_class N
  obtain ⟨Cl,hCl,flowData⟩ := exists_first_ray_lagrangian_total_budgets
  obtain ⟨Cp,hCp,parentData⟩ := exists_exactParent_cylinderWords_to_order (N+1)
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨Cn+Cl+Cp+Real.log 2+Real.log 4,by positivity,?_⟩
  intro μ S ℓ K R B Tparent u ray hK hR hParent sol T I v c W X Y normal inv state smooth
  obtain ⟨Hn,rn,An,Ln,hHn,hrn,hAn,hLn,hCostN,hV,hNormal,hInv⟩ :=
    normalData ray hK hR hParent sol state smooth
  obtain ⟨Hl,rl,Al,Ll,hHl,hrl,hAl,hLl,hCostL,flows⟩ :=
    flowData ray hK hR hParent sol state smooth
  obtain ⟨Hp,rp,Ap,hHp,hrp,hAp,hCostP,words⟩ :=
    parentData ray.time_pos hParent (by norm_num) (zero_lt_one.trans_le hR) le_rfl sol state smooth
  obtain ⟨hW,hC,_⟩ := words.full_state_total_jets ray.time_pos hrp (zero_le_one.trans hHp) smooth
  obtain ⟨hDX,hDY,hVX,_⟩ := flows (N+1)
  let H := Hn*Hl*(Hp+1)
  let r := rn*rl*(4*rp)
  let A := An+Al+Ap
  let L := Ln*Ll
  let Λ := 1+Real.log (1+T)+Real.log K+B
  have hHp₁ : 1 ≤ Hp+1 := by linarith only [hHp]
  have hrp₁ : 1 ≤ 4*rp := by linarith only [hrp]
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hHn hHl) hHp₁
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hrn hrl) hrp₁
  have hA : 0 ≤ A := add_nonneg (add_nonneg hAn hAl) hAp
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hLn hLl
  have hB : 0 ≤ B := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hLog,_⟩ := state
    exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hLog
  have hLogT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le : 1 ≤ 1+T)
  have hLogK := Real.log_nonneg hK
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith only [hB,hLogT,hLogK]
  have hParentCost : Real.log Hp+Real.log rp+Ap ≤ Cp*Λ := hCostP.trans
    (mul_le_mul_of_nonneg_left (by dsimp only [Λ]; linarith only [hLogT,hLogK]) hCp.le)
  have hLogHp : Real.log (Hp+1) ≤ Real.log 2+Real.log Hp := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Hp ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith only [hHp])
  have hCost : Real.log H+Real.log r+A+Real.log L ≤ (Cn+Cl+Cp+Real.log 2+Real.log 4)*Λ := by
    dsimp only [H,r,A,L]
    rw [Real.log_mul (by positivity : Hn*Hl ≠ 0) (by positivity : Hp+1 ≠ 0),
      Real.log_mul (by positivity : Hn ≠ 0) (by positivity : Hl ≠ 0),
      Real.log_mul (by positivity : rn*rl ≠ 0) (by positivity : 4*rp ≠ 0),
      Real.log_mul (by positivity : rn ≠ 0) (by positivity : rl ≠ 0),
      Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity : rp ≠ 0),
      Real.log_mul (by positivity : Ln ≠ 0) (by positivity : Ll ≠ 0)]
    have hSmall := mul_le_mul_of_nonneg_left hΛ (add_nonneg h2 h4)
    nlinarith only [hCostN,hCostL,hParentCost,hLogHp,hSmall]
  have cap {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
      a ≤ a*b*d ∧ b ≤ a*b*d ∧ d ≤ a*b*d :=
    ⟨(le_mul_of_one_le_right (zero_le_one.trans ha) hb).trans
        (le_mul_of_one_le_right (by positivity) hd),
      (le_mul_of_one_le_left (zero_le_one.trans hb) ha).trans
        (le_mul_of_one_le_right (by positivity) hd),
      le_mul_of_one_le_left (zero_le_one.trans hd) (one_le_mul_of_one_le_of_one_le ha hb)⟩
  have hHN := (cap hHn hHl hHp₁).1
  have hHL := (cap hHn hHl hHp₁).2.1
  have hHP := (cap hHn hHl hHp₁).2.2
  have hrN := (cap hrn hrl hrp₁).1
  have hrL := (cap hrn hrl hrp₁).2.1
  have hrP := (cap hrn hrl hrp₁).2.2
  have hAN : An ≤ A := by dsimp only [A]; linarith only [hAl,hAp]
  have hAL : Al ≤ A := by dsimp only [A]; linarith only [hAn,hAp]
  have hAP : Ap ≤ A := by dsimp only [A]; linarith only [hAn,hAl]
  have factor {D l : ℝ} (hD : 0 ≤ D) (hl : 0 ≤ l) (hDH : D ≤ H) (hlL : l ≤ L) (j : ℕ) :
      D*profileTimeFactor l j ≤ H*profileTimeFactor L j := by
    unfold profileTimeFactor
    gcongr
  have liftJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} {q : ℕ} {a ρ : ℝ} {D E' : ℕ → ℝ}
      (h : ProfileTotalJetBound T f q 0 a ρ D) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) (ha : a ≤ A)
      (hD : ∀ j, 0 ≤ D j) (hDE : ∀ j, D j ≤ E' j) :
      ProfileTotalJetBound T f q 0 A r E' := by
    intro t j hj x m
    apply (h t j hj x m).trans
    have hWeight : weight (m+j+0) a ρ ≤ weight (m+j+0) A r := by unfold weight; gcongr
    exact mul_le_mul (hDE j) hWeight (by unfold weight; positivity) ((hD j).trans (hDE j))
  have bN (j : ℕ) := factor (zero_le_one.trans hHn) (zero_le_one.trans hLn) hHN
    (le_mul_of_one_le_right (zero_le_one.trans hLn) hLl) j
  have bL (j : ℕ) := factor (zero_le_one.trans hHl) (zero_le_one.trans hLl) hHL
    (le_mul_of_one_le_left (zero_le_one.trans hLl) hLn) j
  have posN (j : ℕ) := mul_nonneg (zero_le_one.trans hHn) (profileTimeFactor_nonneg (zero_le_one.trans hLn) j)
  have posL (j : ℕ) := mul_nonneg (zero_le_one.trans hHl) (profileTimeFactor_nonneg (zero_le_one.trans hLl) j)
  exact ⟨H,r,A,L,hH,hr,hA,hL,hCost,
    liftJets hV (zero_le_one.trans hrn) hrN hAN (fun _ => zero_le_one.trans hHn) (fun _ => hHN),
    liftJets hC (zero_le_one.trans hrp₁) hrP hAP (fun _ => zero_le_one.trans hHp₁) (fun _ => hHP),
    liftJets hW (zero_le_one.trans hrp₁) hrP hAP (fun _ => zero_le_one.trans hHp₁) (fun _ => hHP),
    liftJets hNormal (zero_le_one.trans hrn) hrN hAN posN bN,
    liftJets hInv (zero_le_one.trans hrn) hrN hAN posN bN,
    liftJets hDX (zero_le_one.trans hrl) hrL hAL posL bL,
    liftJets hDY (zero_le_one.trans hrl) hrL hAL posL bL,
    liftJets hVX (zero_le_one.trans hrl) hrL hAL posL bL⟩

end ChaplyginBlowup.Seed
