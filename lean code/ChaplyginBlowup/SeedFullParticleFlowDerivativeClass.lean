import ChaplyginBlowup.SeedFullForwardPositionClass
import ChaplyginBlowup.SeedInverseTimeClassOnParentMaps
import ChaplyginBlowup.SeedPhysicalFlowJacobianReadout
import ChaplyginBlowup.SeedWeightedInverseLabelJacobian
import ChaplyginBlowup.SeedDistortionFromActualMaps
import ChaplyginBlowup.SeedInverseMatrixLogCost

/-! The four actual displacement and deformation fields in the seed
derivative class, on the same closed flow. The common constants pay
for all spatial orders and the first two physical time derivatives. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

/-- The four flow fields in the exact seed class, each in its own
physical or label coordinates. Time derivatives are within the closed slab. -/
def SeedFlowSpatialTimeJets (T a R A r H : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let I := Icc (0:ℝ) T
  let X (z : SpaceTime) := Φ z.1 z.2
  ∀ (i : Fin 3) (t : I),
    let U (q : ℝ) (x : Space) := Φ q x-x
    let V (q : ℝ) (x : Space) := (Φ q).symm x-x
    let F (q : ℝ) (x : Space) := velocityJacobian X (q,x)-1
    let G (q : ℝ) (x : Space) := inverseFlowJacobian X (q,x)-1
    WeightedSpatialJets a R A r H (fun x => iteratedDerivWithin i.val (fun q => U q x) I (t:ℝ)) ∧
    WeightedSpatialJets a R A r H (fun x => iteratedDerivWithin i.val (fun q => V q x) I (t:ℝ)) ∧
    WeightedSpatialJets a R A r H (fun x => iteratedDerivWithin i.val (fun q => F q x) I (t:ℝ)) ∧
    WeightedSpatialJets a R A r H (fun x => iteratedDerivWithin i.val (fun q => G q x) I (t:ℝ))

set_option maxHeartbeats 19000000 in
theorem exists_full_particle_flow_derivative_class :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {T a R B Bflow speed K : ℝ} {f : Flow},
    0 < T → 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ speed → 1 ≤ K → Real.log K ≤ Bflow →
    WeightedSeedStateClass f T a R B →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    let I := Icc (0:ℝ) T
    let Q := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let D := max 1 ‖spatialMatrixAction‖ * max 1 ‖spatialOperatorEntries‖
    let radius := (1+speed*T/R)^a
    let C := 10+Real.log D+max 0 B+max 0 Bflow+Real.log (1+T)+Real.log radius
    ClosedSlabFlowRegularity T X (Function.uncurry f.v) →
    ContDiffOn ℝ ∞ X Q → ContDiffOn ℝ ∞ Y Q →
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C₀*(1+C) ∧
      SeedFlowSpatialTimeJets T a R A r H Φ := by
  obtain ⟨cD,hcD,displacement⟩ := exists_parent_displacement_uniform_weighted_class
  obtain ⟨cX,hcX,forward⟩ := exists_forward_position_class_on_closed_parent
  obtain ⟨cY,hcY,backward⟩ := exists_inverse_position_time_class_on_parent
  obtain ⟨cF,hcF,gradient⟩ := exists_weighted_forward_deformation_jets_from_position
  let k := cF*(2:ℝ)^16
  let cM := (2*cX+1)+k*(1+cX)
  let c := cD+cX+cY+205+3*cM
  have k₀ : 0 ≤ k := by dsimp only [k]; positivity
  have cM₀ : 0 ≤ cM := by dsimp only [cM]; positivity
  have cpos : 0 < c := by dsimp only [c]; positivity
  refine ⟨3*c,by positivity,?_⟩
  intro T a R B Bflow speed K f hT ha hu hR sp hK Kcost state smooth limit Φ initial I Q X Y D radius C
    regular smoothX smoothY low
  have geom := seed_flow_distortion_of_actual_maps hK Kcost Φ initial regular.path_rate smoothX smoothY low
  have d₀ : 0 ≤ speed*T/R := div_nonneg (mul_nonneg sp hT.le) (zero_le_one.trans hR)
  have d₁ : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hRad : 0 ≤ Real.log radius := Real.log_nonneg (Real.one_le_rpow (le_add_of_nonneg_right d₀) ha)
  have hTime := Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)
  have hC : 0 ≤ C := by
    dsimp only [C]
    linarith only [Real.log_nonneg d₁,le_max_left (0:ℝ) B,le_max_left (0:ℝ) Bflow,hTime,hRad]
  have K_C : Real.log K ≤ C := by
    apply Kcost.trans
    dsimp only [C]
    linarith only [Real.log_nonneg d₁,le_max_left (0:ℝ) B,le_max_right (0:ℝ) Bflow,hTime,hRad]
  have C₁ : 1 ≤ 1+C := le_add_of_nonneg_right hC
  obtain ⟨HD,AD,hHD,hAD,costD,jetsD⟩ :=
    displacement hT le_rfl ha hu hR sp state geom smooth limit Φ initial regular.path_rate
  obtain ⟨HX,AX,hHX,hAX,costX,jetsX⟩ :=
    forward hT ha hu hR sp state geom smooth limit Φ initial regular.path_rate smoothX
  obtain ⟨HY,rY,AY,hHY,hrY,hAY,costY,jetsY⟩ :=
    backward hT le_rfl ha hu hR sp state geom smooth limit Φ initial regular.path_rate
  let M := HX*Real.exp (k*(1+AX))
  let E := AX+(1+AX)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hHX (Real.one_le_exp (by positivity))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have costM : Real.log M+E ≤ cM*(1+C) := by
    have costAX : AX ≤ cX*(1+C) := by linarith only [costX,Real.log_nonneg hHX]
    have kcost : k*(1+AX) ≤ k*((1+cX)*(1+C)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [costAX,C₁]) k₀
    have xcost : Real.log HX+(AX+(1+AX)) ≤ (2*cX+1)*(1+C) := by
      nlinarith only [costX,costAX,C₁]
    dsimp only [M,E,cM]
    rw [Real.log_mul (zero_lt_one.trans_le hHX).ne' (Real.exp_pos _).ne',Real.log_exp]
    calc
      _ ≤ (2*cX+1)*(1+C)+k*((1+cX)*(1+C)) := by linarith only [kcost,xcost]
      _ = _ := by ring
  let F (i : Fin 3) (t : I) (x : Space) :=
    iteratedDerivWithin i.val (fun q => velocityJacobian X (q,x)-1) I (t:ℝ)
  let G (i : Fin 3) (t : I) (x : Space) :=
    iteratedDerivWithin i.val (fun q => inverseFlowJacobian X (q,x)-1) I (t:ℝ)
  have jetsF (i : Fin 3) (t : I) : WeightedSpatialJets a R E 1 M (F i t) := by
    intro m
    have matBudget : M = HX*Real.exp (cF*(1+AX)*(2:ℝ)^16) := by
      dsimp only [M,k]
      congr 2
      ring
    simpa only [F,matBudget,E,one_mul,mul_one] using
      gradient hT hHX (show (1:ℝ) ≤ 1 from le_rfl) hAX X smoothX jetsX i t m
  let MG := 200*K^3*M^2
  let rG := (K*M+2)*Real.exp E
  have jetsG (i : Fin 3) (t : I) : WeightedSpatialJets a R E rG MG (G i t) := by
    simpa only [one_mul] using weighted_inverse_label_jacobian_time_jets hT ha hM hK hE
      (show (1:ℝ) ≤ 1 from le_rfl) regular smoothX smooth.fst (fun t x => (low t x).2) jetsF i t
  obtain ⟨hMG,hrG,costG⟩ := inverse_matrix_log_cost hM hK hE
  have costG' : Real.log MG+Real.log rG+E ≤ (205+3*cM)*(1+C) := by
    apply costG.trans
    linarith only [C₁,K_C,costM]
  let W := c*(1+C)
  have W₀ : 0 ≤ W := mul_nonneg cpos.le (zero_le_one.trans C₁)
  have expW : 1 ≤ Real.exp W := Real.one_le_exp W₀
  have promote {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      {u : Space → U} {J r A : ℝ} (hJ : 1 ≤ J) (hr : 1 ≤ r) (hA : 0 ≤ A)
      (hCost : Real.log J+Real.log r+A ≤ W) (data : WeightedSpatialJets a R A r J u) :
      WeightedSpatialJets a R W (Real.exp W) (Real.exp W) u := by
    have jLog := Real.log_nonneg hJ
    have rLog := Real.log_nonneg hr
    have sA : A ≤ W := by linarith only [hCost,jLog,rLog]
    have sR : r ≤ Real.exp W := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hr)).mp
      (by linarith only [hCost,jLog,hA])
    have sJ : J ≤ Real.exp W := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hJ)).mp
      (by linarith only [hCost,rLog,hA])
    exact data.mono sA (zero_le_one.trans hr) sR (zero_le_one.trans hJ) sJ
  have enough {M : ℝ} (h : M ≤ c) : M*(1+C) ≤ W :=
    mul_le_mul_of_nonneg_right h (zero_le_one.trans C₁)
  have enoughD := enough (M := cD) (by dsimp only [c]; linarith only [hcX,hcY,cM₀])
  have enoughX := enough (M := cX) (by dsimp only [c]; linarith only [hcD,hcY,cM₀])
  have enoughY := enough (M := cY) (by dsimp only [c]; linarith only [hcD,hcX,cM₀])
  have enoughF := enough (M := cM) (by dsimp only [c]; linarith only [hcD,hcX,hcY,cM₀])
  have enoughG := enough (M := 205+3*cM) (by dsimp only [c]; linarith only [hcD,hcX,hcY])
  have size : Real.log (Real.exp W)+Real.log (Real.exp W)+W ≤ (3*c)*(1+C) := by
    simp only [Real.log_exp,W]
    apply le_of_eq
    ring
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  let U (i : Fin 3) (t : I) (x : Space) :=
    iteratedDerivWithin i.val (fun q => X (q,x)-x) I (t:ℝ)
  let V (i : Fin 3) (t : I) (x : Space) :=
    iteratedDerivWithin i.val (fun q => Y (q,x)-x) I (t:ℝ)
  have readX (i : Fin 3) (t : I) : U i t = fun x =>
      iteratedDerivWithin i.val (fun q => Φ q x) I (t:ℝ)-(if i.val = 0 then x else 0) := by
    funext x
    have read : derivWithin (fun q => Φ q x-x) I = derivWithin (fun q => Φ q x) I :=
      funext (fun _ => derivWithin_sub_const (f := fun q => Φ q x) x)
    fin_cases i
    · rfl
    · change iteratedDerivWithin 1 (fun q => Φ q x-x) I t =
        iteratedDerivWithin 1 (fun q => Φ q x) I t-0
      simp only [iteratedDerivWithin_one,read,sub_zero]
    · change iteratedDerivWithin 2 (fun q => Φ q x-x) I t =
        iteratedDerivWithin 2 (fun q => Φ q x) I t-0
      simp only [iteratedDerivWithin_succ (n := 1),iteratedDerivWithin_one,read,sub_zero]
  refine ⟨Real.exp W,Real.exp W,W,expW,expW,W₀,size,fun i t => ?_⟩
  change WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (U i t) ∧
    WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (V i t) ∧
    WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (F i t) ∧
    WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (G i t)
  rw [readX]
  have one : (1:ℝ) ≤ 1 := le_rfl
  have source : WeightedSpatialJets a R AX 1 HX
      (fun x => iteratedDerivWithin i.val (fun q => Φ q x) I (t:ℝ)-(if i.val = 0 then x else 0)) :=
    jetsX i t
  refine ⟨promote hHX one hAX (by simpa only [Real.log_one,add_zero] using costX.trans enoughX) source,
    ?_,promote hM one hE (by simpa only [Real.log_one,add_zero] using costM.trans enoughF) (jetsF i t),
    promote hMG hrG hE (costG'.trans enoughG) (jetsG i t)⟩
  fin_cases i
  · have read : V 0 t = fun x => Φ t₀ ((Φ t).symm x)-x := by
      funext x
      change (Φ t).symm x-x = Φ 0 ((Φ t).symm x)-x
      rw [initial]
    change WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (V 0 t)
    rw [read]
    exact promote hHD one hAD (by simpa only [Real.log_one,add_zero] using costD.trans enoughD)
      (jetsD t t₀)
  · have read : V 1 t = fun x => derivWithin (fun q => (Φ q).symm x) I (t:ℝ) := by
      funext x
      simp only [V,Y,show (1:Fin 3).val=1 from rfl,iteratedDerivWithin_one,derivWithin_sub_const]
    change WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (V 1 t)
    rw [read]
    exact promote hHY hrY hAY (costY.trans enoughY) (fun m => (jetsY t m).1)
  · have read : V 2 t = fun x => derivWithin (derivWithin (fun q => (Φ q).symm x) I) I (t:ℝ) := by
      funext x
      simp only [V,Y,show (2:Fin 3).val=2 from rfl,iteratedDerivWithin_succ (n := 1),
        iteratedDerivWithin_one,derivWithin_sub_const_fun]
    change WeightedSpatialJets a R W (Real.exp W) (Real.exp W) (V 2 t)
    rw [read]
    exact promote hHY hrY hAY (costY.trans enoughY) (fun m => (jetsY t m).2)

end ChaplyginBlowup.Seed
