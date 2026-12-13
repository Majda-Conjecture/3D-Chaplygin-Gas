import ChaplyginBlowup.ScaledSlabSobolevBaseTrace
import ChaplyginBlowup.OuterSeedScaledPhysicalWordBudget
import ChaplyginBlowup.CompactSlabPhysicalL2Jets

/-! Recover a polynomial-in-X bound for the actual b+m graph from
frequency-scaled physical words on a compact spatial support. The two
applications use respectively two time derivatives and one. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev

/-- The original, frequency-scaled space derivatives of each closed-time jet. -/
def seedPhysicalWordBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T freq X : ℝ) (k q : ℕ) (F : SpaceTime → E) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let jet (i : ℕ) := orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) F
  ∀ (i : Fin (q+1)) (l : List (Fin 3)) (t : I),
    eLpNorm (orderedDerivative (l.map axis) (fun x => jet i.val (t,x))) 2 volume ≤ ENNReal.ofReal
      (freq^(i.val+l.length)*(X^k*(X^k)^l.length*(l.length.factorial:ℝ)^2))

private theorem seed_physical_word_budgets_add {X : ℝ} (hx : 2 ≤ X) (p n : ℕ) :
    X^(p*(n+1))*(n.factorial:ℝ)^2+X^(p*(n+1))*(n.factorial:ℝ)^2 ≤
    X^((p+1)*(n+1))*(n.factorial:ℝ)^2 := by
  rw [← add_mul,← two_mul,Nat.add_mul,one_mul,pow_add]
  have hpow : 2 ≤ X^(n+1) := hx.trans ((le_of_eq (pow_one X).symm).trans
    (pow_le_pow_right₀ (one_le_two.trans hx) (Nat.succ_le_succ (Nat.zero_le n))))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ X^(n+1)*X^(p*(n+1)) := mul_le_mul_of_nonneg_right hpow
      (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans hx) _)
    _ = _ := mul_comm _ _

private theorem seed_graph_order_shift (b k : ℕ) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ n : ℕ,
    angularFourierFactor*2^(b+n)*(X^k*(X^k)^(b+n)*((b+n).factorial:ℝ)^2)
      ≤ X^(p*(n+1))*(n.factorial:ℝ)^2 := by
  let r (x : ℝ) := 8*x^k
  let c (x : ℝ) := angularFourierFactor*x^k*(r x)^b*(b.factorial:ℝ)^2
  have xr := HasSeedScalePowerBound.coordinate.pow k
  have hr : HasSeedScalePowerBound r := (HasSeedScalePowerBound.const 8).mul xr
  have hc : HasSeedScalePowerBound c :=
    (((HasSeedScalePowerBound.const angularFourierFactor).mul xr).mul (hr.pow b)).mul
      (HasSeedScalePowerBound.const ((b.factorial:ℝ)^2))
  have growth := hc.max hr
  rcases growth with ⟨p,budget⟩
  refine ⟨p,?_⟩
  intro X hx n
  have x0 := (by norm_num : (0:ℝ) ≤ 2).trans hx
  have pay := (le_abs_self _).trans (budget X hx)
  have pr : r X ≤ X^p := (le_max_right _ _).trans pay
  have pc : c X ≤ X^p := (le_max_left _ _).trans pay
  have rn : 0 ≤ r X := mul_nonneg (by norm_num) (pow_nonneg x0 _)
  have positiveFourier := angularFourierFactor_pos
  have factor := factorial_add_sq_le b n
  calc
    _ ≤ angularFourierFactor*2^(b+n)*(X^k*(X^k)^(b+n)*
        (4^b*(b.factorial:ℝ)^2*(4^n*(n.factorial:ℝ)^2))) := by gcongr
    _ = (c X*(r X)^n)*(n.factorial:ℝ)^2 := by
      dsimp only [c,r]
      simp only [pow_add,mul_pow]
      rw [show (8:ℝ)^b = 2^b*4^b by rw [← mul_pow]; norm_num,
        show (8:ℝ)^n = 2^n*4^n by rw [← mul_pow]; norm_num]
      ring
    _ ≤ (X^p*(X^p)^n)*(n.factorial:ℝ)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul pc (pow_le_pow_left₀ rn pr _) (pow_nonneg rn _) (pow_nonneg x0 _)) (sq_nonneg _)
    _ = _ := by rw [pow_mul,pow_succ]; ring

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 6000000 in
theorem compact_seed_graphs_from_physical_gevrey_words {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (b k : ℕ) :
    ∃ p : ℕ, ∀ {X T freq : ℝ}, 2 ≤ X → (hT : 0 < T) → (hf : 0 < freq) →
    ∀ (q : ℕ) {K : Set Space} (_hK : IsCompact K) {F : SpaceTime → E},
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x)=0) →
    ∃ Z : ∀ n, scaledSlabSobolevGraph E hT.le hf q (b+n),
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := E) hT.le hf q (b+n) (Z n) t : Space → E)
        =ᵐ[volume] fun x => F (t,x)) ∧
      (seedPhysicalWordBounds T freq X k q F →
        ∀ n, ‖Z n‖ ≤ X^(p*(n+1))*(n.factorial:ℝ)^2) := by
  have shiftExists := seed_graph_order_shift b k
  rcases shiftExists with ⟨p,shift⟩
  refine ⟨p,?_⟩
  intro X T freq hx hT hf q K hK F I S smooth off
  have jets := exists_compactSlab_physicalL2Jets hT hK smooth off
  rcases jets with ⟨Y,rep,weak,rate⟩
  let U (i : Fin (q+1)) := Y i.val
  let Z (n : ℕ) := scaledSlabSobolevOfPhysicalTraces hT.le hf q (b+n) U
    (fun i => weak i.val) (fun i l t _ => rate i.val l t)
  refine ⟨Z,?_,?_⟩
  · intro n t
    have val := scaledSlabSobolevValue_ofPhysicalTraces hT.le hf q (b+n) U
      (fun i => weak i.val) (fun i l t _ => rate i.val l t) t
    change scaledSlabSobolevBaseTrace (E := E) hT.le hf q (b+n) (Z n) t = Y 0 [] t at val
    have sameAt (x : Space) := congrArg (fun e : HilbertSpatialL2 E => (e : Space → E) x) val
    exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall sameAt) (rep 0 [] t)
  intro bounds n
  let j := b+n
  let H := X^k*(X^k)^j*(j.factorial:ℝ)^2
  have x1 := one_le_two.trans hx
  have pos := zero_le_one.trans x1
  have base := one_le_pow₀ (n := k) x1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  apply le_trans _ (shift X hx n)
  apply scaled_seed_graph_le_of_physical_words hT.le hf hH q j U (fun i => weak i.val)
    (fun i l t _ => rate i.val l t)
  intro i l hl t
  have lj : l.length ≤ j := hl.trans (Nat.sub_le _ _)
  have weight : X^k*(X^k)^l.length*(l.length.factorial:ℝ)^2 ≤ H :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ base lj) (pow_nonneg pos _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le lj) _) (sq_nonneg _)
      (mul_nonneg (pow_nonneg pos _) (pow_nonneg (pow_nonneg pos _) _))
  have price := (bounds i l t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left weight (pow_nonneg hf.le _)))
  change ‖Y i.val (l.map axis) t‖ ≤ _
  rw [Lp.norm_def,eLpNorm_congr_ae (rep i.val (l.map axis) t)]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top price) ENNReal.ofReal_ne_top).mpr price |>.trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hf.le _) hH))

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 8500000 in
/-- Both graphs are determined by their physical traces. Their total norm
inherits a single exponent fixed before the frequency and the Mach number. -/
theorem compact_seed_physical_pair_budget (b k : ℕ) :
    ∃ p : ℕ, ∀ {X T freq : ℝ}, 2 ≤ X → (hT : 0 < T) → (hf : 0 < freq) →
    ∀ {K : Set Space} (_hK : IsCompact K) (F H : SpaceTime → AcousticFibre),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ H S →
    (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) → (∀ t ∈ I, ∀ x ∉ K, H (t,x) = 0) →
    ∀ (u : ∀ n, ScaledSoundCorrectionSpace hT.le hf (b+n)) (v : ∀ n, ScaledSoundSourceSpace hT.le hf (b+n)),
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+n) (u n) t : Space → AcousticFibre)
      =ᵐ[volume] fun x => F (t,x)) →
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (v n) t : Space → AcousticFibre)
      =ᵐ[volume] fun x => H (t,x)) →
    seedPhysicalWordBounds T freq X k 2 F → seedPhysicalWordBounds T freq X k 1 H →
    ∀ n, ‖u n‖+‖v n‖ ≤ X^(p*(n+1))*(n.factorial:ℝ)^2 := by
  have witness := compact_seed_graphs_from_physical_gevrey_words (E := AcousticFibre) b k
  rcases witness with ⟨p,graph⟩
  refine ⟨p+1,?_⟩
  intro X T freq hx ht hf K hK F H I S sF sH fOff hOff u v uval vval bu bv n
  have dataU := graph hx ht hf 2 hK sF fOff
  rcases dataU with ⟨U,uRep,hU⟩
  have dataV := graph hx ht hf 1 hK sH hOff
  rcases dataV with ⟨V,vRep,hV⟩
  have eu : u n = U n := scaledSlabSobolevBaseTrace_injective (E := AcousticFibre) ht hf 2 (b+n)
    (ContinuousMap.ext fun t => Lp.ext ((uval n t).trans (uRep n t).symm))
  have ev : v n = V n := scaledSlabSobolevBaseTrace_injective (E := AcousticFibre) ht hf 1 (b+n)
    (ContinuousMap.ext fun t => Lp.ext ((vval n t).trans (vRep n t).symm))
  exact ((add_le_add (eu.symm ▸ hU bu n : ‖u n‖ ≤ _) (ev.symm ▸ hV bv n : ‖v n‖ ≤ _))).trans
    (seed_physical_word_budgets_add hx p n)

end ChaplyginBlowup.Seed
