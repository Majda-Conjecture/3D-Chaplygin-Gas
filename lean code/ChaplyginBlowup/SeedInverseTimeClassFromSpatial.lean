import ChaplyginBlowup.SeedInversePositionProductJets
import ChaplyginBlowup.SeedPhysicalVelocityTimeJets

/-! Both time derivatives of the physical inverse in eq:flow-time-chain.
Lemma 3.4 pays one spatial shift for DY and a second shift for D(Y_t).
Each Leibniz estimate places the actual velocity or its time derivative
in weighted L². The two shifts cost a constant times the original
logarithmic budget and leave the exponent m^16 unchanged. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight

private theorem inverse_time_weight_mono (m : ℕ) {A A' L L' : ℝ}
    (hL : 0 ≤ L) (radius : L ≤ L') (exponent : A ≤ A') : weight m A L ≤ weight m A' L' := by
  unfold weight
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL radius _) (sq_nonneg _))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right exponent (by positivity)))
    (Real.exp_pos _).le (mul_nonneg (pow_nonneg (hL.trans radius) _) (sq_nonneg _))

set_option maxHeartbeats 9500000 in
theorem exists_inverse_position_time_class_from_spatial :
    ∃ C : ℝ, 0 < C ∧ ∀ {T a R B M A L : ℝ} {f : Flow}, 0 < T → 0 ≤ a → 1 ≤ M → 0 ≤ A → 1 ≤ L →
    WeightedSeedStateClass f T a R B →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    ∀ Φ : ℝ → Space ≃ₜ Space,
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (Φ z.1).symm z.2) (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) I (t:ℝ)) →
    (∀ (t : I) (m : ℕ) x, ‖iteratedFDeriv ℝ (m+1) ((Φ t).symm : Space → Space) x‖ ≤
      M*weight (m+1) A L) →
    ∃ H K E : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ E ∧ Real.log H+Real.log K+E ≤
        C*(1+B+Real.log M+Real.log L+A) ∧
      ∀ (t : I) (m : ℕ),
        let Y₁ := iteratedFDeriv ℝ m (fun x => derivWithin (fun s => (Φ s).symm x) I (t:ℝ))
        let Y₂ := iteratedFDeriv ℝ m (fun x => derivWithin (derivWithin (fun s => (Φ s).symm x) I) I (t:ℝ))
        let W := H*weight m E K
        (MemLp Y₁ 2 ν ∧ lpNorm Y₁ 2 ν ≤ W ∧ ∀ x, conjugatingWeight a R x*‖Y₁ x‖ ≤ W) ∧
        (MemLp Y₂ 2 ν ∧ lpNorm Y₂ 2 ν ≤ W ∧ ∀ x, conjugatingWeight a R x*‖Y₂ x‖ ≤ W) := by
  obtain ⟨d,hd,translate⟩ := lemma_3_4
  let e := d*(2:ℝ)^16
  have ep : 0 < e := by dsimp only [e]; positivity
  refine ⟨20+6*e,by linarith only [ep],?_⟩
  intro T a R B M A L f ht ha oneM nonA oneL state smooth Φ I ν sy ode spatial
  obtain ⟨H,K,F,oneH,oneK,nonF,budget,vTime⟩ := state.physical_velocity_time_jets ht smooth
  let p := 1+B+Real.log M+Real.log L+A
  let A₁ := A+(1+A)
  let S := A₁+F
  let E := S+(1+S)
  let radius := L*K
  let J := M*L*Real.exp (e*(1+A))
  let P := 3*J*H
  let Q := P*radius*Real.exp (e*(1+S))
  let U := 3*(Q+J)*H
  have oneRadius : 1 ≤ radius := one_le_mul_of_one_le_of_one_le oneL oneK
  have oneJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneM oneL)
    (Real.one_le_exp (mul_nonneg ep.le (by positivity)))
  have oneP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) oneJ) oneH
  have non₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have nonS : 0 ≤ S := add_nonneg non₁ nonF
  have nonE : 0 ≤ E := by dsimp only [E]; positivity
  have oneQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneP oneRadius)
    (Real.one_le_exp (mul_nonneg ep.le (by positivity)))
  have q₀ := zero_le_one.trans oneQ
  have j₀ := zero_le_one.trans oneJ
  have h₀ := zero_le_one.trans oneH
  have oneU : 1 ≤ U := oneP.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left q₀ : J ≤ Q+J) (by norm_num)) h₀)
  have payAmplitude : P ≤ U := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left q₀ : J ≤ Q+J) (by norm_num)) h₀
  have mpos := zero_lt_one.trans_le oneM
  have lpos := zero_lt_one.trans_le oneL
  have hpos := zero_lt_one.trans_le oneH
  have kpos := zero_lt_one.trans_le oneK
  have jpos := zero_lt_one.trans_le oneJ
  have ppos := zero_lt_one.trans_le oneP
  have qpos := zero_lt_one.trans_le oneQ
  have rpos := zero_lt_one.trans_le oneRadius
  have logM := Real.log_nonneg oneM
  have logL := Real.log_nonneg oneL
  have logH := Real.log_nonneg oneH
  have logK := Real.log_nonneg oneK
  have b₀ : 0 ≤ B := by linarith only [budget,logH,logK,nonF]
  have onep : 1 ≤ p := by dsimp only [p]; linarith only [b₀,logM,logL,nonA]
  have posp := zero_lt_one.trans_le onep
  have hlo : Real.log H ≤ p := by dsimp only [p]; linarith only [budget,logK,nonF,logM,logL,nonA]
  have oneA_le : 1+A ≤ p := by dsimp only [p]; linarith only [b₀,logM,logL]
  have oneS_le : 1+S ≤ 3*p := by dsimp only [p,S,A₁]; linarith only [budget,logH,logK,b₀,logM,logL,nonA]
  have e_le : E ≤ 5*p := by dsimp only [p,E,S,A₁]; linarith only [budget,logH,logK,b₀,logM,logL,nonA]
  have logRadius : Real.log radius ≤ p := by
    rw [show radius = L*K from rfl,Real.log_mul lpos.ne' kpos.ne']
    dsimp only [p]
    linarith only [budget,logH,nonF,logM,nonA]
  have logJ : Real.log J ≤ (1+e)*p := by
    rw [show J = M*L*Real.exp (e*(1+A)) from rfl,
      Real.log_mul (mul_pos mpos lpos).ne' (Real.exp_pos _).ne',
      Real.log_mul mpos.ne' lpos.ne',Real.log_exp,add_mul,one_mul]
    have first : Real.log M+Real.log L ≤ p := by
      dsimp only [p]
      linarith only [b₀,nonA]
    exact add_le_add first (mul_le_mul_of_nonneg_left oneA_le ep.le)
  have log3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)).trans_eq (by norm_num)
  have log6 : Real.log 6 ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)).trans_eq (by norm_num)
  have logP : Real.log P ≤ (4+e)*p := by
    rw [show P = 3*J*H from rfl,Real.log_mul (mul_pos (by norm_num) jpos).ne' hpos.ne',
      Real.log_mul (by norm_num : (3:ℝ) ≠ 0) jpos.ne']
    nlinarith only [log3,logJ,hlo,onep]
  have logQ : Real.log Q ≤ (5+4*e)*p := by
    rw [show Q = P*radius*Real.exp (e*(1+S)) from rfl,
      Real.log_mul (mul_pos ppos rpos).ne' (Real.exp_pos _).ne',
      Real.log_mul ppos.ne' rpos.ne',Real.log_exp]
    nlinarith only [logP,logRadius,mul_le_mul_of_nonneg_left oneS_le ep.le]
  have sum : Q+J ≤ 2*Q*J := by
    nlinarith only [le_mul_of_one_le_right q₀ oneJ,le_mul_of_one_le_left j₀ oneQ]
  have mU : U ≤ 6*Q*J*H := by
    dsimp only [U]
    nlinarith only [mul_le_mul_of_nonneg_right sum h₀]
  have logU : Real.log U ≤ (12+5*e)*p := by
    refine (Real.log_le_log (zero_lt_one.trans_le oneU) mU).trans ?_
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) qpos) jpos).ne' hpos.ne',
      Real.log_mul (mul_pos (by norm_num) qpos).ne' jpos.ne',
      Real.log_mul (by norm_num : (6:ℝ) ≠ 0) qpos.ne']
    nlinarith only [log6,logQ,logJ,hlo,onep]
  have price : Real.log U+Real.log radius+E ≤ (20+6*e)*p := by
    nlinarith only [logU,logRadius,e_le,posp.le,mul_nonneg ep.le posp.le]
  have shift (m : ℕ) {a₀ r : ℝ} (ha₀ : 0 ≤ a₀) (hr : 1 ≤ r) :
      weight (m+1) a₀ r ≤ r*Real.exp (e*(1+a₀))*weight m (a₀+(1+a₀)) r := by
    rw [show e*(1+a₀) = d*(1+a₀)*(2:ℝ)^16 by dsimp only [e]; ring]
    simpa only [zero_mul,Real.exp_zero,one_mul,add_zero,pow_one,inv_one,one_pow,Nat.cast_one,
      mul_one,one_add_one_eq_two] using (translate m 1 a₀ 0 r 1 ha₀ le_rfl hr zero_lt_one le_rfl).1
  have l_le : L ≤ radius := le_mul_of_one_le_right lpos.le oneK
  have k_le : K ≤ radius := le_mul_of_one_le_left kpos.le oneL
  have fS : F ≤ S := le_add_of_nonneg_left non₁
  have jS : A₁ ≤ S := le_add_of_nonneg_right nonF
  have se : S ≤ E := le_add_of_nonneg_right (by positivity)
  have matrix (t : I) (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m (fderiv ℝ ((Φ t).symm : Space → Space)) x‖ ≤
      J*weight m S radius := by
    rw [norm_iteratedFDeriv_fderiv]
    calc
      _ ≤ M*weight (m+1) A L := spatial t m x
      _ ≤ M*(L*Real.exp (e*(1+A))*weight m A₁ L) := mul_le_mul_of_nonneg_left (shift m nonA oneL) mpos.le
      _ = J*weight m A₁ L := by dsimp only [J]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_time_weight_mono m lpos.le l_le jS) j₀
  have vData (t : I) (m : ℕ) :
      let V := iteratedFDeriv ℝ m (f.v t)
      MemLp V 2 ν ∧ lpNorm V 2 ν ≤ H*weight m F K ∧ ∀ x, conjugatingWeight a R x*‖V x‖ ≤ H*weight m F K := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero,weight,mul_assoc] using vTime (0:Fin 3) m t
  have vtData (t : I) (m : ℕ) :
      let V := iteratedFDeriv ℝ m (fun x => derivWithin (fun s => f.v s x) I (t:ℝ))
      MemLp V 2 ν ∧ lpNorm V 2 ν ≤ H*weight m F K ∧ ∀ x, conjugatingWeight a R x*‖V x‖ ≤ H*weight m F K := by
    simpa only [show (1:Fin 3).val = 1 from rfl,iteratedDerivWithin_one,weight,mul_assoc] using vTime (1:Fin 3) m t
  have enlarge (m : ℕ) {G : Space → Space} {F' : ℝ} (up : F ≤ F') :
      let Z := iteratedFDeriv ℝ m G
      (MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ H*weight m F K ∧ ∀ x, conjugatingWeight a R x*‖Z x‖ ≤ H*weight m F K) →
      MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ H*weight m F' radius ∧ ∀ x, conjugatingWeight a R x*‖Z x‖ ≤ H*weight m F' radius := by
    intro Z h
    have paid := mul_le_mul_of_nonneg_left (inverse_time_weight_mono m kpos.le k_le up) h₀
    exact ⟨h.1,h.2.1.trans paid,fun x => (h.2.2 x).trans paid⟩
  have first (t : I) (m : ℕ) :
      let Z := iteratedFDeriv ℝ m (fun x => derivWithin (fun s => (Φ s).symm x) I (t:ℝ))
      MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ P*weight m S radius ∧ ∀ x, conjugatingWeight a R x*‖Z x‖ ≤ P*weight m S radius := by
    have p := inverse_velocity_product_on_actual_map ht state Φ h₀ j₀ rpos.le rpos.le nonS
      ode sy smooth.fst t (matrix t) (fun j => enlarge j fS (vData t j)) m
    simpa only [P,max_self] using p
  have matrix₁ (t : I) (m : ℕ) (x : Space) :
      let Yₜ (x : Space) := derivWithin (fun s => (Φ s).symm x) I (t:ℝ)
      ‖iteratedFDeriv ℝ m (fderiv ℝ Yₜ) x‖ ≤ Q*weight m E radius := by
    intro Yₜ
    rw [norm_iteratedFDeriv_fderiv]
    have χ : 1 ≤ conjugatingWeight a R x := by
      unfold conjugatingWeight
      exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
        (div_nonneg ha (by norm_num))
    calc
      _ ≤ conjugatingWeight a R x*‖iteratedFDeriv ℝ (m+1) Yₜ x‖ :=
        le_mul_of_one_le_left (norm_nonneg _) χ
      _ ≤ P*weight (m+1) S radius := (first t (m+1)).2.2 x
      _ ≤ P*(radius*Real.exp (e*(1+S))*weight m E radius) :=
        mul_le_mul_of_nonneg_left (shift m nonS oneRadius) ppos.le
      _ = _ := by dsimp only [Q]; ring
  refine ⟨U,radius,E,oneU,oneRadius,nonE,price,?_⟩
  intro t m Y₁ Y₂ W
  have b₁ : P*weight m S radius ≤ W := by
    have w : 0 ≤ weight m E radius := by unfold weight; positivity
    exact (mul_le_mul_of_nonneg_left (inverse_time_weight_mono m rpos.le le_rfl se) ppos.le).trans
      (mul_le_mul_of_nonneg_right payAmplitude w)
  obtain ⟨mem,norm,pt⟩ := first t m
  constructor
  · exact ⟨mem,norm.trans b₁,fun x => (pt x).trans b₁⟩
  have dy (j : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ ((Φ t).symm : Space → Space)) x‖ ≤ J*weight j E radius :=
    (matrix t j x).trans (mul_le_mul_of_nonneg_left (inverse_time_weight_mono j rpos.le le_rfl se) j₀)
  have out := inverse_acceleration_products_on_actual_map ht state Φ h₀ j₀ q₀ rpos.le rpos.le nonE ode sy
    smooth.fst t dy (matrix₁ t) (fun j => enlarge j (fS.trans se) (vData t j))
    (fun j => enlarge j (fS.trans se) (vtData t j)) m
  simpa only [W,U,max_self] using out

end ChaplyginBlowup.Seed
