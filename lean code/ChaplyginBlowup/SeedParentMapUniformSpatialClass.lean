import ChaplyginBlowup.SeedParentMapPositiveSpatialJets

/-! Absorb the calculated spatial-flow costs into the logarithmic
derivative budget of eq:physical-flow-class. No constant depends on the
spatial order or the selected Mach number. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

set_option maxHeartbeats 5100000 in
private theorem parent_map_log_cost {D a T K H c e C : ℝ}
    (hD : 1 ≤ D) (hT : 0 ≤ T) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hC : 1 ≤ C)
    (radius : Real.log (D^a) ≤ C) (time : Real.log (1+T) ≤ C)
    (distortion : Real.log K ≤ C) (velocity : Real.log H ≤ C) :
    let J := (D^(2*a)*(6*K^6))^(1/2:ℝ)
    let A := 40*C+(1+40*C)
    let M := 1+c*max (T*(J*H)) (Real.exp (e*(1+40*C)*(3:ℝ)^16))
    1 ≤ M ∧ 0 ≤ A ∧ Real.log M+A ≤ (91+c+41*e*(3:ℝ)^16)*(1+C) := by
  intro J A M
  have base := zero_lt_one.trans_le hD
  have k := zero_lt_one.trans_le hK
  have h := zero_lt_one.trans_le hH
  have c₀ := zero_le_one.trans hC
  have ht : 0 < 1+T := by linarith only [hT]
  have toExp {u : ℝ} (pos : 0 < u) (bound : Real.log u ≤ C) : u ≤ Real.exp C :=
    (Real.exp_log pos).symm.le.trans (Real.exp_le_exp.mpr bound)
  have logBase : a*Real.log D ≤ C := by rwa [Real.log_rpow base] at radius
  have log6 : Real.log 6 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)).trans_eq (by norm_num)
  have jq : 0 < D^(2*a)*(6*K^6) := mul_pos (Real.rpow_pos_of_pos base _)
    (mul_pos (by norm_num) (pow_pos k _))
  have jp : 0 < J := Real.rpow_pos_of_pos jq _
  have jprice : Real.log J ≤ 7*C := by
    rw [show J = (D^(2*a)*(6*K^6))^(1/2:ℝ) from rfl,Real.log_rpow jq,
      Real.log_mul (Real.rpow_pos_of_pos base _).ne' (mul_pos (by norm_num) (pow_pos k 6)).ne',
      Real.log_rpow base,Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (pow_pos k 6).ne',Real.log_pow]
    linarith only [logBase,log6,distortion,hC]
  have tBound : T ≤ Real.exp C := (le_add_of_nonneg_left zero_le_one).trans (toExp ht time)
  have jBound : J ≤ Real.exp (7*C) :=
    (Real.exp_log jp).symm.le.trans (Real.exp_le_exp.mpr jprice)
  have hBound := toExp h velocity
  let B := (9+41*e*(3:ℝ)^16)*(1+C)
  have b₀ : 0 ≤ B := by dsimp only [B]; positivity
  have finite : T*(J*H) ≤ Real.exp B := calc
    _ ≤ Real.exp C*(Real.exp (7*C)*Real.exp C) :=
      mul_le_mul tBound (mul_le_mul jBound hBound h.le (Real.exp_pos _).le)
        (mul_nonneg jp.le h.le) (Real.exp_pos _).le
    _ = Real.exp (9*C) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have pos : 0 ≤ 41*e*(3:ℝ)^16*(1+C) := by positivity
      dsimp only [B]
      nlinarith only [pos]
  have shifted : Real.exp (e*(1+40*C)*(3:ℝ)^16) ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    have first : 1+40*C ≤ 41*(1+C) := by linarith only [c₀]
    have paid := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left first he) (by positivity : (0:ℝ) ≤ 3^16)
    have positive : 0 ≤ 9*(1+C) := by positivity
    dsimp only [B]
    nlinarith only [paid,positive]
  have max₀ : 0 ≤ max (T*(J*H)) (Real.exp (e*(1+40*C)*(3:ℝ)^16)) :=
    (Real.exp_pos _).le.trans (le_max_right _ _)
  have oneM : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg hc max₀)
  have mCap : M ≤ Real.exp (c+B) := calc
    _ ≤ Real.exp B+c*Real.exp B := add_le_add (Real.one_le_exp b₀)
      (mul_le_mul_of_nonneg_left (max_le finite shifted) hc)
    _ = (1+c)*Real.exp B := by ring
    _ ≤ _ := by
      rw [Real.exp_add]
      have hOne : 1+c ≤ Real.exp c := by simpa only [add_comm 1 c] using Real.add_one_le_exp c
      exact mul_le_mul_of_nonneg_right hOne (Real.exp_pos _).le
  have logM := (Real.log_le_log (zero_lt_one.trans_le oneM) mCap).trans_eq (Real.log_exp _)
  have ampl : 0 ≤ A := by dsimp only [A]; positivity
  have cScale := le_mul_of_one_le_right hc (le_add_of_nonneg_right c₀ : 1 ≤ 1+C)
  refine ⟨oneM,ampl,?_⟩
  dsimp only [A,B] at logM ⊢
  nlinarith only [logM,cScale,c₀]

set_option maxHeartbeats 6800000 in
theorem exists_parent_map_uniform_spatial_class :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {T U a R B Bflow speed : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f U a R B → HasSeedFlowDistortion f U Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let radius := (1+speed*T/R)^a
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ H A : ℝ, 1 ≤ H ∧ 0 ≤ A ∧ Real.log H+A ≤ C₀*(1+C) ∧
      ∀ j : ℕ, 0 < j → ∀ (t : I) (x : Space),
        ‖iteratedFDeriv ℝ j (Φ t : Space → Space) x‖ ≤ H*weight j A 1 ∧
        ‖iteratedFDeriv ℝ j ((Φ t).symm : Space → Space) x‖ ≤ H*weight j A 1 := by
  obtain ⟨c,e,hc,he,maps⟩ := exists_parent_map_spatial_class
  refine ⟨91+c+41*e*(3:ℝ)^16,by positivity,?_⟩
  intro T U a R B Bflow speed f ht time ha hu hR sp state geo smooth cap Φ start ode I radius D C
  obtain ⟨K,H,hK,logK,hH,logH,estim⟩ := maps ht time ha hu hR sp state geo smooth cap Φ start ode
  have base : 1 ≤ 1+speed*T/R := le_add_of_nonneg_right (div_nonneg (mul_nonneg sp ht.le) (zero_le_one.trans hR))
  have hrad := Real.log_nonneg (Real.one_le_rpow base ha)
  have htime := Real.log_nonneg (le_add_of_nonneg_right ht.le : 1 ≤ 1+T)
  have hdim : 0 ≤ Real.log D := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have limits : 1 ≤ C ∧ Real.log radius ≤ C ∧ Real.log (1+T) ≤ C ∧ B ≤ C ∧ Bflow ≤ C := by
    dsimp only [C]
    have low := le_max_left (0:ℝ) B
    have lowFlow := le_max_left (0:ℝ) Bflow
    have high := le_max_right (0:ℝ) B
    have highFlow := le_max_right (0:ℝ) Bflow
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨one,rd,td,bd,fd⟩ := limits
  have budget := parent_map_log_cost base ht.le hK hH hc.le he.le one rd td (logK.trans fd) (logH.trans bd)
  exact ⟨_,_,budget.1,budget.2.1,budget.2.2,estim⟩

set_option maxHeartbeats 7100000 in
theorem exists_parent_displacement_uniform_weighted_class :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {T U a R B Bflow speed : ℝ} {f : Flow},
    0 < T → T ≤ U → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed →
    WeightedSeedStateClass f U a R B → HasSeedFlowDistortion f U Bflow →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) →
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let radius := (1+speed*T/R)^a
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ∃ M A : ℝ, 1 ≤ M ∧ 0 ≤ A ∧ Real.log M+A ≤ C₀*(1+C) ∧
      ∀ (s t : I) (m : ℕ),
        let W (x : Space) := Φ t ((Φ s).symm x)-x
        let F := iteratedFDeriv ℝ m W
        let bound := M*weight m A 1
        MemLp F 2 ν ∧ lpNorm F 2 ν ≤ bound ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ bound := by
  obtain ⟨c,hc,weighted⟩ := exists_parent_spatial_displacement_jets
  obtain ⟨e,he,shift⟩ := lemma_3_4
  let c₁ := max 1 c
  have c₁p : 1 ≤ c₁ := le_max_left _ _
  refine ⟨91+c₁+41*e*(3:ℝ)^16,by positivity,?_⟩
  intro T U a R B Bflow speed f ht sub ha hu hr sp state geo smooth cap Φ start ode I ν radius D C
  obtain ⟨K,H,hK,logK,hH,logH,jets⟩ := weighted ht sub ha hu hr sp state geo smooth cap Φ start ode
  have base : 1 ≤ 1+speed*T/R := le_add_of_nonneg_right (div_nonneg (mul_nonneg sp ht.le) (zero_le_one.trans hr))
  have rd₀ : 0 ≤ Real.log radius := Real.log_nonneg (Real.one_le_rpow base ha)
  have td₀ := Real.log_nonneg (le_add_of_nonneg_right ht.le : 1 ≤ 1+T)
  have oneD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have limits : 1 ≤ C ∧ Real.log radius ≤ C ∧ Real.log (1+T) ≤ C ∧ B ≤ C ∧ Bflow ≤ C := by
    dsimp only [C]
    have low := le_max_left (0:ℝ) B
    have lowFlow := le_max_left (0:ℝ) Bflow
    have high := le_max_right (0:ℝ) B
    have highFlow := le_max_right (0:ℝ) Bflow
    have dim := Real.log_nonneg oneD
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨one,rd,td,bd,fd⟩ := limits
  let J := ((1+speed*T/R)^(2*a)*(6*K^6))^(1/2:ℝ)
  let A := 40*C+(1+40*C)
  let Eg := Real.exp (e*(1+40*C)*(3:ℝ)^16)
  let S := max (T*(J*H)) Eg
  let M := 1+c₁*S
  have cost := parent_map_log_cost base ht.le hK hH (zero_le_one.trans c₁p) he.le one rd td
    (logK.trans fd) (logH.trans bd)
  have nonA := cost.2.1
  refine ⟨M,A,cost.1,nonA,cost.2.2,?_⟩
  intro s t m W F bound
  let P := weight m A 1
  have P₁ : 1 ≤ P := by
    have fact : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    dsimp only [P,weight]
    rw [one_pow,one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ fact)
      (Real.one_le_exp (mul_nonneg nonA (by positivity)))
  have P₀ := zero_le_one.trans P₁
  have S₀ : 0 ≤ S := (Real.exp_pos _).le.trans (le_max_right _ _)
  have J₀ : 0 ≤ J := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans base) _)
    (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hK) _))) _
  have mass₀ : 0 ≤ T*(J*H) := mul_nonneg ht.le (mul_nonneg J₀ (zero_le_one.trans hH))
  have tcap : |(t:ℝ)-(s:ℝ)| ≤ T := abs_le.mpr
    ⟨by linarith only [t.property.1,s.property.2],by linarith only [t.property.2,s.property.1]⟩
  have g₀ : |(t:ℝ)-(s:ℝ)| * (J*H) ≤ S*P :=
    (mul_le_mul_of_nonneg_right tcap (mul_nonneg J₀ (zero_le_one.trans hH))).trans
      ((le_mul_of_one_le_right mass₀ P₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P₀))
  have forty : (0:ℝ) ≤ 40*C := mul_nonneg (by norm_num) (zero_le_one.trans one)
  have g₁ : weight (m+2) (40*C) 1 ≤ S*P := by
    have loss : weight (m+2) (40*C) 1 ≤ Eg*P := by
      simpa only [Eg,P,A,zero_mul,Real.exp_zero,one_mul,add_zero,one_pow,inv_one,
        Nat.cast_ofNat,mul_one,show (1:ℝ)+2=3 by norm_num] using
        (shift m 2 (40*C) 0 1 1 forty le_rfl le_rfl zero_lt_one le_rfl).1
    exact loss.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P₀)
  have raw := max_le g₀ g₁
  obtain ⟨mem,size,pt⟩ := jets s t m
  have p₂ : S*P ≤ bound := by
    change S*P ≤ (1+c₁*S)*P
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left S₀ c₁p).trans (le_add_of_nonneg_left zero_le_one)) P₀
  refine ⟨mem,(size.trans (by simpa only [J,weight,one_pow,one_mul] using raw)).trans p₂,?_⟩
  intro x
  have pointwise_budget : c*(S*P) ≤ bound := by
    change c*(S*P) ≤ (1+c₁*S)*P
    calc
      _ = (c*S)*P := (mul_assoc _ _ _).symm
      _ ≤ (c₁*S)*P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) S₀) P₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) P₀
  exact ((pt x).trans (mul_le_mul_of_nonneg_left
    (by simpa only [J,weight,one_pow,one_mul] using raw) hc.le)).trans pointwise_budget

end ChaplyginBlowup.Seed
