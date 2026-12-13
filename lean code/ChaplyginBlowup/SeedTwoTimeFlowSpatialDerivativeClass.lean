import ChaplyginBlowup.SeedTwoTimeParticleSobolevBounds
import ChaplyginBlowup.SeedWeightedCompleteFlowOrderCost
import ChaplyginBlowup.SeedFlowSpatialOrderAbsorption

/-! Logarithmic derivative budget on the initialized forward and backward
maps. The largest current velocity derivative enters once in the time
integral. All orders and both directions use one chosen particle flow. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

set_option maxHeartbeats 19000000 in
theorem corrected_seed_two_time_spatial_class {T aw R B Bflow speed : ℝ} {f : Flow}
    (ht : 0 < T) (ha : 0 ≤ aw) (hu : aw ≤ 3/2) (hr : 1 ≤ R) (sp : 0 ≤ speed)
    (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (cap : ∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed)
    (budget : HasSeedFlowDistortion f T Bflow)
    (Φ : ℝ → Space ≃ₜ Space) (start : ∀ x, Φ 0 x = x)
    (ode : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) (Icc 0 T) (t:ℝ)) :
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => conjugatingWeight aw R x ^ 2
    let radius := (1+speed*T/R)^aw
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let C := 10 + Real.log D + max 0 B + max 0 Bflow + Real.log (1+T) + Real.log radius
    ∃ K H : ℝ, 1 ≤ K ∧ Real.log K ≤ Bflow ∧ 1 ≤ H ∧ Real.log H ≤ B ∧
      let Y (s t : I) (x : Space) := Φ t ((Φ s).symm x)
      (∀ (s t : I), MemLp (fun x => Y s t x-x) 2 ν ∧ lpNorm (fun x => Y s t x-x) 2 ν ≤
        |(t:ℝ)-(s:ℝ)| * ((((1+speed*T/R)^(2*aw)*(6*K^6))^(1/2:ℝ))*H)) ∧
      ∀ r : ℕ, 2 ≤ r → ∀ j : Fin r, ∀ s t : I,
        let Z := iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)
        MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ (r.factorial:ℝ)^2 * Real.exp (40*C*(r:ℝ)^16) := by
  intro I ν radius D C
  have rp := zero_lt_one.trans_le hr
  obtain ⟨Ψ,K,L,H,Kv,A,_,_,unique,oneK,logK,oneL,logL,oneH,oneKv,signA,price,_,lowest,above⟩ :=
    seed_particle_displacements_on_closed_history ht ha rp sp state smooth cap budget
  have same (s t : I) :
      (fun x => Φ t ((Φ s).symm x)-x) = (fun x => Ψ t ((Ψ s).symm x)-x) := by
    have matchMaps := unique Φ start ode
    rw [matchMaps t.property,matchMaps s.property]
  have d₀ : 0 ≤ speed*T/R := div_nonneg (mul_nonneg sp ht.le) rp.le
  have oneRadius : 1 ≤ radius := Real.one_le_rpow (le_add_of_nonneg_right d₀) ha
  have oneD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have logBase := Real.log_nonneg oneD
  have tCap := Real.log_nonneg (le_add_of_nonneg_right ht.le : 1 ≤ 1+T)
  have radCap := Real.log_nonneg oneRadius
  have bMax : 0 ≤ max 0 B := le_max_left _ _
  have fMax : 0 ≤ max 0 Bflow := le_max_left _ _
  have hb := le_max_right (0:ℝ) B
  have hf := le_max_right (0:ℝ) Bflow
  have lim : 1 ≤ C ∧ B ≤ C ∧ Bflow ≤ C ∧ 9+Real.log D ≤ C ∧ Real.log (1+T) ≤ C ∧ Real.log radius ≤ C := by
    dsimp only [C]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨oneC,bc,fc,dimc,tc,rc⟩ := lim
  have toExp {z : ℝ} (pos : 0 < z) (h : Real.log z ≤ C) : z ≤ Real.exp C :=
    (Real.exp_log pos).symm.le.trans (Real.exp_le_exp.mpr h)
  have tExp := toExp (by linarith only [ht] : 0 < 1+T) tc
  have kExp := toExp (zero_lt_one.trans_le oneK) (logK.trans fc)
  have lExp := toExp (zero_lt_one.trans_le oneL) (logL.trans bc)
  have hlog := Real.log_nonneg oneH
  have kvlog := Real.log_nonneg oneKv
  have hExp := toExp (zero_lt_one.trans_le oneH) (by linarith only [price,signA,kvlog,bc])
  have kvExp := toExp (zero_lt_one.trans_le oneKv) (by linarith only [price,signA,hlog,bc])
  have aCap : A ≤ C := by linarith only [price,hlog,kvlog,bc]
  have ep : 2 ≤ Real.exp C := by linarith only [Real.add_one_le_exp C,oneC]
  refine ⟨K,H,oneK,logK,oneH,by linarith only [price,signA,kvlog],?_,?_⟩
  · intro s t
    change MemLp (fun x => Φ t ((Φ s).symm x)-x) 2 ν ∧
      lpNorm (fun x => Φ t ((Φ s).symm x)-x) 2 ν ≤ _
    rw [same s t]
    exact lowest s t
  intro r r₂ j s t
  change MemLp (iteratedFDeriv ℝ (j.val+1) (fun x => Φ t ((Φ s).symm x)-x)) 2 ν ∧
    lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => Φ t ((Φ s).symm x)-x)) 2 ν ≤ _
  rw [same s t]
  obtain ⟨mem,raw⟩ := (above r r₂).2 j s t
  have geo := weighted_complete_flow_order_cost ht.le oneK oneL ep d₀ hr
    (by simpa only [abs_of_nonneg ha] using hu : |aw| ≤ 3/2) 1 r r₂
    (by simpa only [pow_one] using tExp) (by simpa only [pow_one] using kExp) (by simpa only [pow_one] using lExp)
  let normScale := T*((r:ℝ)*(H*DerivativeWeight.weight r A Kv))
  have non : 0 ≤ normScale := by
    have k₀ := zero_le_one.trans oneKv
    have h₀ := zero_le_one.trans oneH
    dsimp only [normScale,DerivativeWeight.weight]
    positivity
  have grow := weighted_displacement_absorb_order (one_le_two.trans r₂) oneC ht.le
    (zero_le_one.trans oneRadius) (zero_le_one.trans oneH) (zero_le_one.trans oneKv)
    ((le_add_of_nonneg_left zero_le_one : T ≤ 1+T).trans tExp) (toExp (zero_lt_one.trans_le oneRadius) rc)
    hExp kvExp aCap dimc
  have matrixEq : (max 1 ‖spatialMatrixAction‖*(3:ℝ)^(r-1))*max 1 ‖spatialOperatorEntries‖ =
      D*(3:ℝ)^(r-1) := by dsimp only [D]; ring
  rw [matrixEq] at raw
  exact ⟨mem,raw.trans ((mul_le_mul_of_nonneg_right geo non).trans grow)⟩

end ChaplyginBlowup.Seed
