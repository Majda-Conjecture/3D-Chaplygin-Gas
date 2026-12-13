import ChaplyginBlowup.PhysicalPiolaFlowCoefficients

/-! The constants in the flow composition and the determinant expansion
are collected before the high background norm is inserted. In particular
the product in the mass estimate uses only one high factor. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open Sobolev

private theorem flowCoefficient_polynomials {x : ℝ} (hx : 9 ≤ x) :
    x+x*(3+x*(x*x)) ≤ x^6 ∧ 1+2*x*x+x ≤ x^4 ∧
    x^4*(x*x^7+x*x^7*x) ≤ x^14 ∧ x^14+x^3+x*x*x^17 ≤ x^21 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  refine ⟨?_,?_,?_,?_⟩ <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem exists_physicalPiolaFlow_orderCost (a₀ g : ℕ) :
    ∃ e : ℕ, ∀ {P K J a R N₀ N₁ V₀ V₁ H : ℝ} {m : ℕ}, 2 ≤ P → 1 ≤ R →
    |a| ≤ (3:ℝ)/2 → 4 ≤ m → 1 ≤ K → 1 ≤ J → K ≤ P^g → J ≤ 6*K^6 →
    0 < N₀ → 0 < N₁ → 0 < V₀ → 0 < V₁ → 1 ≤ H →
    let θ (k : ℕ) := ((k:ℝ)+1)^3*Real.log ((k:ℝ)+2)
    let Z (u : ℕ) := P^(u*(m+1))*Real.exp ((u:ℝ)*θ m)
    N₀ ≤ P^g → N₁ ≤ Z g*H → V₀ ≤ P^a₀ → V₁ ≤ (3:ℝ)^(m+1)*H →
    ∀ (X v : SpaceTime → Space) (c : SpaceTime → ℝ) (t : ℝ),
    let Y (x : Space) := X (t,x)
    let ρ (z : SpaceTime) := (c z)⁻¹
    let F (x : Space) := spatialOperatorEntries (velocityJacobian X (t,x)-1)
    let A (x : Space) := spatialOperatorEntries (velocityJacobian v (t,Y x))
    let D (x : Space) := spatialOperatorEntries (velocitySkew v (t,Y x)+conjugatingTransport a R v (t,Y x) • 1)
    ContDiff ℝ ∞ (fun x => c (t,x)) → ContDiff ℝ ∞ (fun x => v (t,x)) →
    (∀ x, c (t,x) ∈ Icc P⁻¹ P) → ∀ {d L : ℝ},
    hasPhysicalCompositionBounds Y 4 d J K L N₀ → hasPhysicalCompositionBounds Y m d J K L N₁ →
    CoordinateL2Bound F 4 N₀ → CoordinateL2Bound F m N₁ →
    let phys (k : ℕ) (V : ℝ) :=
      (∀ j ≤ k, MemLp (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => c (t,x)-1)) 2 volume ≤ V) ∧
      ∀ j ≤ k+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ V
    phys 4 V₀ → phys m V₁ →
    let cap := Z e*H
    CoordinateL2Bound F m cap ∧ CoordinateL2Bound (fun x => lagrangianMass X ρ (t,x)-1) m cap ∧
      CoordinateL2Bound A m cap ∧ CoordinateL2Bound D m cap := by
  obtain ⟨Cs,Cm,Cw,hCs,hCm,hCw,readout⟩ := exists_physicalPiolaFlowCoefficients_at_order
  let U := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Space →L[ℝ] Space)
  let aMat := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
  let M := 12+Cs+Cm+Cw+‖U‖+‖spatialOperatorEntries‖
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ)<2)
  obtain ⟨u,hu⟩ := exists_nat_ge (8+Real.log aMat)
  let s := l+g+3
  let r := 12+11*s+u+6*g+a₀+l
  refine ⟨r*21,?_⟩
  intro P K J a R N₀ N₁ V₀ V₁ H m hP hR ha hm hK hJ hKa hJK hN₀ hN₁ hV₀ hV₁ hH
    θ Z hNb hNh hVb hVh X v c t Y ρ F A D hc hv hRange d L hG₀ hG₁ hF₀ hF₁ phys h0 h1 cap
  let x := Z r
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_two.trans hP
  have hK₀ := zero_le_one.trans hK
  have hJ₀ := zero_le_one.trans hJ
  have hH₀ := zero_le_one.trans hH
  have logOne (k : ℕ) (hk : 4 ≤ k) : 1 ≤ Real.log ((k:ℝ)+2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans
      (by exact_mod_cast (by omega : 3 ≤ k+2)))
  have hθ : 0 ≤ θ m := mul_nonneg (by positivity) (zero_le_one.trans (logOne m hm))
  have monoZ {q w : ℕ} (hq : q ≤ w) : Z q ≤ Z w :=
    mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_right _ hq))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hθ))
      (Real.exp_pos _).le (pow_nonneg hP₀ _)
  have scale {q k : ℕ} {h : ℝ} (hk : k ≤ m) (hq : q ≤ r) (hh : h ≤ (r:ℝ)*θ m) :
      P^(q*(k+1))*Real.exp h ≤ x :=
    mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul hq (Nat.succ_le_succ hk)))
      (Real.exp_le_exp.mpr hh) (Real.exp_pos _).le (pow_nonneg hP₀ _)
  have power {q : ℕ} (hq : q ≤ r) : P^q ≤ x :=
    (pow_le_pow_right₀ hP₁ (show q ≤ q*(m+1) by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (show 1 ≤ m+1 by omega))).trans
      ((le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg q) hθ))).trans (monoZ hq))
  have hM : M ≤ P^l := hl.le.trans (pow_le_pow_left₀ zero_le_two hP l)
  have hM₀ : 12 ≤ M := by
    dsimp only [M]; linarith only [hCs.le,hCm.le,hCw.le,U.opNorm_nonneg,spatialOperatorEntries.opNorm_nonneg]
  have hMx := hM.trans (power (by dsimp only [r]; omega))
  have hx : 9 ≤ x := (by norm_num : (9:ℝ) ≤ 12).trans (hM₀.trans hMx)
  have hx₁ : 1 ≤ x := (by norm_num : (1:ℝ) ≤ 9).trans hx
  have hx₀ := zero_le_one.trans hx₁
  have hEntryP : ‖spatialOperatorEntries‖ ≤ P^l := (show ‖spatialOperatorEntries‖ ≤ M by
    dsimp only [M]; linarith only [hCs.le,hCm.le,hCw.le,U.opNorm_nonneg]).trans hM
  have hCsx : Cs ≤ x := (show Cs ≤ M by dsimp only [M]; linarith only [hCm.le,hCw.le,U.opNorm_nonneg,spatialOperatorEntries.opNorm_nonneg]).trans hMx
  have hCmx : Cm ≤ x := (show Cm ≤ M by dsimp only [M]; linarith only [hCs.le,hCw.le,U.opNorm_nonneg,spatialOperatorEntries.opNorm_nonneg]).trans hMx
  have hCwx : Cw ≤ x := (show Cw ≤ M by dsimp only [M]; linarith only [hCs.le,hCm.le,U.opNorm_nonneg,spatialOperatorEntries.opNorm_nonneg]).trans hMx
  have hUx : ‖U‖ ≤ x := (show ‖U‖ ≤ M by dsimp only [M]; linarith only [hCs.le,hCm.le,hCw.le,spatialOperatorEntries.opNorm_nonneg]).trans hMx
  have hEx := hEntryP.trans (power (by dsimp only [r]; omega))
  have hrG : g ≤ r := by dsimp only [r]; omega
  have hNx := hNb.trans (power hrG)
  have hVx := hVb.trans (power (by dsimp only [r]; omega))
  have hKx := hKa.trans (power hrG)
  have hNhi := hNh.trans (mul_le_mul_of_nonneg_right (monoZ hrG) hH₀)
  have hJx : J ≤ x := calc
    _ ≤ P^3*(P^g)^6 := hJK.trans (mul_le_mul ((by norm_num : (6:ℝ)≤2^3).trans
      (pow_le_pow_left₀ zero_le_two hP 3)) (pow_le_pow_left₀ hK₀ hKa 6) (by positivity) (by positivity))
    _ = P^(3+g*6) := by rw [pow_add,pow_mul]
    _ ≤ x := power (by dsimp only [r]; omega)
  let PJ := 2+‖spatialOperatorEntries‖*(K+1)
  have hPJ : PJ ≤ P^s := by
    have hK1 : K+1 ≤ P^(g+1) := calc
      _ ≤ P^g+P^g := add_le_add hKa (one_le_pow₀ hP₁)
      _ ≤ _ := by rw [← two_mul,pow_succ']; exact mul_le_mul_of_nonneg_right hP (by positivity)
    have h1 : ‖spatialOperatorEntries‖*(K+1) ≤ P^(l+g+1) :=
      (mul_le_mul hEntryP hK1 (by linarith only [hK]) (by positivity)).trans_eq (by rw [←pow_add]; congr 1 <;> omega)
    have h2 : (2:ℝ) ≤ P^(l+g+1) := hP.trans (le_self_pow₀ hP₁ (by omega))
    calc
      PJ ≤ P^(l+g+1)+P^(l+g+1) := add_le_add h2 h1
      _ = 2*P^(l+g+1) := (two_mul _).symm
      _ ≤ P*P^(l+g+1) := mul_le_mul_of_nonneg_right hP (pow_nonneg hP₀ _)
      _ = P^((l+g+1)+1) := (pow_succ' P _).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)
  have hCube {k : ℕ} (hk : k ≤ m) : ((k:ℝ)+1)^3 ≤ θ m :=
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl) _).trans
      (le_mul_of_one_le_right (by positivity) (logOne m hm))
  have hCast {k : ℕ} (hk : k ≤ r) : (k:ℝ)*θ m ≤ (r:ℝ)*θ m :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hθ
  have heSmall {a : ℝ} (ha : a ≤ θ m) : Real.exp a ≤ x := calc
    _ ≤ P^(0*(m+1))*Real.exp a := by simp
    _ ≤ x := scale le_rfl (Nat.zero_le _) (ha.trans (by simpa only [Nat.cast_one,one_mul] using hCast (by dsimp only [r]; omega : 1 ≤ r)))
  have h2pow (k : ℕ) (hk : k ≤ m) : (2:ℝ)^k ≤ x := calc
    _ ≤ P^k := pow_le_pow_left₀ zero_le_two hP k
    _ ≤ P^(m+1) := pow_le_pow_right₀ hP₁ (hk.trans (Nat.le_succ _))
    _ ≤ P^(m+1)*Real.exp (θ m) :=
      le_mul_of_one_le_right (pow_nonneg hP₀ _) (Real.one_le_exp hθ)
    _ = Z 1 := by simp only [Z,Nat.cast_one,one_mul]
    _ ≤ x := monoZ (by dsimp only [r]; omega)
  have h3pow (k : ℕ) (hk : k ≤ m+1) : (3:ℝ)^k ≤ x := calc
    _ ≤ (Real.exp 2)^k := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (2:ℝ)]) _
    _ = Real.exp ((k:ℝ)*2) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := heSmall ((show (k:ℝ)*2 ≤ ((m:ℝ)+1)^3 by
      have hmk : (k:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hk
      have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [hmk,h4,sq_nonneg (m:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]).trans (hCube le_rfl))
  have hVhi := hVh.trans (mul_le_mul_of_nonneg_right (h3pow (m+1) le_rfl) hH₀)
  let W (k : ℕ) := |a| * (max 1 R⁻¹)^(k+1)*(2:ℝ)^((k+1)^2)
  let S (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)
  let B (k : ℕ) (V : ℝ) := (S k+‖spatialOperatorEntries‖*(3+‖U‖*((2:ℝ)^k*W k)))*V
  let E (k : ℕ) := 1+2*K*J+P^((6*g+3)*(k+1))*Real.exp ((8+Real.log aMat)*
    (((k:ℝ)+1)^3*max 1 (Real.log ((k:ℝ)+2))))
  let detFactor (k : ℕ) := PJ^(11*(k+1))*Real.exp (5*((k:ℝ)+1)^3)
  have hW₀ (k : ℕ) : 0 ≤ W k := by dsimp only [W]; positivity
  have hS₀ (k : ℕ) : 0 ≤ S k := by dsimp only [S]; positivity
  have hW (k : ℕ) (hk : k ≤ m) : W k ≤ x := by
    have ht : max 1 R⁻¹ = 1 := max_eq_left (by simpa only [inv_one] using
      (inv_le_inv₀ (zero_lt_one.trans_le hR) zero_lt_one).mpr hR)
    dsimp only [W]; rw [ht,one_pow,mul_one]
    calc
      _ ≤ (2:ℝ)*(2:ℝ)^((k+1)^2) :=
        mul_le_mul_of_nonneg_right (ha.trans (by norm_num : (3:ℝ)/2 ≤ 2)) (pow_nonneg zero_le_two _)
      _ = (2:ℝ)^((k+1)^2+1) := (pow_succ' _ _).symm
      _ ≤ (Real.exp 1)^((k+1)^2+1) := pow_le_pow_left₀ zero_le_two (by linarith only [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp ((((k+1)^2+1:ℕ):ℝ)) := by rw [←Real.exp_nat_mul,mul_one]
      _ ≤ _ := heSmall (by
        push_cast
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1) (add_le_add (Nat.cast_le.mpr hk) le_rfl) 2
        have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
        apply le_trans _ (hCube le_rfl)
        nlinarith only [hsq,h4,sq_nonneg (m:ℝ),pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3])
  have hS (k : ℕ) (hk : k ≤ m) : S k ≤ x := scale hk (by dsimp only [r]; omega)
    ((mul_le_mul_of_nonneg_left (hCube hk) (by norm_num : (0:ℝ) ≤ 8)).trans
      (by exact_mod_cast hCast (by dsimp only [r]; omega : 8 ≤ r)))
  have hA₁ : 1 ≤ aMat := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hE (k : ℕ) (hk₀ : 4 ≤ k) (hk : k ≤ m) : E k ≤ x^4 := by
    have hθk : θ k ≤ θ m := mul_le_mul
      (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl) _)
      (Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr hk) le_rfl))
      (zero_le_one.trans (logOne k hk₀)) (by positivity)
    have hMain := scale (q := 6*g+3) hk (by dsimp only [r]; omega)
      ((mul_le_mul (hu.trans (Nat.cast_le.mpr (show u ≤ r by dsimp only [r]; omega))) hθk
        (mul_nonneg (by positivity) (zero_le_one.trans (logOne k hk₀))) (Nat.cast_nonneg r)))
    dsimp only [E]; rw [max_eq_right (logOne k hk₀)]
    exact (add_le_add (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hKx zero_le_two) hJx hJ₀ (by positivity))) hMain).trans
      (flowCoefficient_polynomials hx).2.1
  have hDet (k : ℕ) (hk : k ≤ m) : detFactor k ≤ x := by
    have hPJ₀ : 0 ≤ PJ := by dsimp only [PJ]; positivity
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPJ₀ hPJ (11*(k+1)))
      (Real.exp_pos (5*((k:ℝ)+1)^3)).le
    dsimp only [detFactor]
    refine h.trans ?_
    rw [←pow_mul,←Nat.mul_assoc]
    exact scale (q := s*11) hk (by dsimp only [r]; omega)
      ((mul_le_mul_of_nonneg_left (hCube hk) (by norm_num : (0:ℝ) ≤ 5)).trans
        (by exact_mod_cast hCast (by dsimp only [r]; omega : 5 ≤ r)))
  have hB {k : ℕ} (hk : k ≤ m) {V f : ℝ} (hV : 0 ≤ V) (hf : 0 ≤ f) (hVf : V ≤ x*f) : B k V ≤ x^7*f := calc
    _ ≤ (x+x*(3+x*(x*x)))*(x*f) := mul_le_mul
      (add_le_add (hS k hk) (mul_le_mul hEx
        (add_le_add le_rfl (mul_le_mul hUx (mul_le_mul (h2pow k hk) (hW k hk) (hW₀ k) hx₀) (by positivity) hx₀))
        (by positivity) hx₀)) hVf hV (by positivity)
    _ ≤ x^6*(x*f) := mul_le_mul_of_nonneg_right (flowCoefficient_polynomials hx).1 (mul_nonneg hx₀ hf)
    _ = _ := by ring
  have lowB : B 4 V₀ ≤ x^7 := by simpa only [mul_one] using hB hm hV₀.le zero_le_one (hVx.trans_eq (mul_one x).symm)
  have highB := hB le_rfl hV₁.le hH₀ hVhi
  have boundComp {k : ℕ} (h4 : 4 ≤ k) (hk : k ≤ m) {V N C f : ℝ} (hV : 0 ≤ V) (hN : 0 ≤ N)
      (hC : 0 ≤ C) (hCx : C ≤ x) (hf : 0 ≤ f) (hvB : B k V ≤ x^7*f) (hNx' : N ≤ x*f) :
      E k*((3:ℝ)^k*B k V+C*B 4 V₀*N) ≤ x^14*f := by
    have hpos {i : ℕ} {w : ℝ} (hw : 0 ≤ w) : 0 ≤ B i w := by
      dsimp only [B]; exact mul_nonneg (add_nonneg (hS₀ _) (mul_nonneg spatialOperatorEntries.opNorm_nonneg
        (add_nonneg (by norm_num) (mul_nonneg U.opNorm_nonneg (mul_nonneg (by positivity) (hW₀ _)))))) hw
    calc
      _ ≤ x^4*(x*(x^7*f)+x*x^7*(x*f)) := mul_le_mul (hE k h4 hk)
        (add_le_add (mul_le_mul (h3pow k (hk.trans (Nat.le_succ _))) hvB (hpos hV) hx₀)
          (mul_le_mul (mul_le_mul hCx lowB (hpos hV₀.le) hx₀) hNx' hN (by positivity)))
        (by positivity [hpos (i := k) hV,hpos (i := 4) hV₀.le]) (by positivity)
      _ = (x^4*(x*x^7+x*x^7*x))*f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (flowCoefficient_polynomials hx).2.2.1 hf
  have lowComp0 := boundComp (k := 4) le_rfl hm hV₀.le hN₀.le hCs.le hCsx zero_le_one
    (lowB.trans_eq (mul_one _).symm) (hNx.trans_eq (mul_one _).symm)
  have lowComp := lowComp0.trans_eq (mul_one _)
  have hiComp := boundComp (k := m) hm le_rfl hV₁.le hN₁.le hCs.le hCsx hH₀ highB hNhi
  have matComp := boundComp (k := m) hm le_rfl hV₁.le hN₁.le hCm.le hCmx hH₀ highB hNhi
  have hiDet {k : ℕ} (hk : k ≤ m) {N f : ℝ} (hN : 0 ≤ N) (hf : 0 ≤ f) (hNx' : N ≤ x*f) :
      detFactor k*((3:ℝ)^k*N) ≤ x^3*f :=
    (mul_le_mul (hDet k hk) (mul_le_mul (h3pow k (hk.trans (Nat.le_succ _))) hNx' hN hx₀) (by positivity) hx₀).trans_eq (by ring)
  have loDet := (hiDet hm hN₀.le zero_le_one (hNx.trans_eq (mul_one _).symm)).trans_eq (mul_one _)
  have hiD := hiDet le_rfl hN₁.le hH₀ hNhi
  have hPJ₀ : 0 ≤ PJ := by dsimp only [PJ]; positivity
  have hDp (k : ℕ) : 0 ≤ detFactor k := mul_nonneg (pow_nonneg hPJ₀ _) (Real.exp_pos _).le
  have hCross := max_le
    ((mul_le_mul hiComp loDet (mul_nonneg (hDp _) (mul_nonneg (by positivity) hN₀.le)) (by positivity)).trans_eq
      (by ring : x^14*H*x^3 = x^17*H))
    ((mul_le_mul lowComp hiD (mul_nonneg (hDp _) (mul_nonneg (by positivity) hN₁.le)) (by positivity)).trans_eq
      (by ring : x^14*(x^3*H) = x^17*H))
  have rest := readout (a := a) hP (zero_lt_one.trans_le hR) hm X v c hc hv hRange hJ hK hKa hJK
    hN₀ hN₁ hV₀ hV₁ hG₀ hG₁ hF₀ hF₁ h0 h1
  have hCap : x^21*H = cap := by
    dsimp only [cap,x,Z]
    rw [mul_pow,←pow_mul,←Real.exp_nat_mul]
    congr 2
    · congr 1; ring
    · congr 1; push_cast; ring
  have hCrossWeight : 0 ≤ (2:ℝ)^m*Cw := mul_nonneg (pow_nonneg zero_le_two _) hCw.le
  have massCost := add_le_add (add_le_add hiComp hiD)
    (mul_le_mul_of_nonneg_left hCross hCrossWeight)
  have hCo : (2:ℝ)^m*Cw ≤ x*x := mul_le_mul (h2pow m le_rfl) hCwx hCw.le hx₀
  have finalMass := massCost.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hCo
    (mul_nonneg (pow_nonneg hx₀ 17) hH₀))).trans ((by ring : x^14*H+x^3*H+x*x*(x^17*H) =
    (x^14+x^3+x*x*x^17)*H).le.trans (mul_le_mul_of_nonneg_right (flowCoefficient_polynomials hx).2.2.2 hH₀)))
  have mat := (mul_le_mul_of_nonneg_left matComp (by norm_num : (0:ℝ) ≤ 9)).trans
    ((mul_le_mul_of_nonneg_right hx (mul_nonneg (pow_nonneg hx₀ 14) hH₀)).trans
      ((by ring : x*(x^14*H)=x^15*H).le.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hx₁ (by decide : 15 ≤ 21)) hH₀)))
  have liftBound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Space → V} {v : ℝ}
      (h : CoordinateL2Bound f m v) (hv : v ≤ x^21*H) : CoordinateL2Bound f m cap := by
    intro l hl
    exact ⟨(h l hl).1,(h l hl).2.trans (hv.trans_eq hCap)⟩
  exact ⟨liftBound hF₁ (hNhi.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hx₁ (by decide)) hH₀)),
    liftBound rest.1 finalMass,liftBound rest.2.1 mat,liftBound rest.2.2 mat⟩

end ChaplyginBlowup.Acoustic
