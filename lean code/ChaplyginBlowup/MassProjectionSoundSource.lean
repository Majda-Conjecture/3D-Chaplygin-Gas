import ChaplyginBlowup.MassProjectionSharpTrace
import ChaplyginBlowup.AcousticPressureBackgroundTrace
import ChaplyginBlowup.AcousticPressureSoundSpeedBudget
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The projected source in the proof of (3.74) with ρ = 1/c.
All quantitative inputs are the sound-speed range and the physical
background norm of the manuscript. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz
open Sobolev (coordinateJet)

private theorem one_add_le_next_pow {P x : ℝ} (hP : 2 ≤ P) {n : ℕ} (h : x ≤ P^n) :
    1+x ≤ P^(n+1) := by
  have h₁ : 1 ≤ P := one_le_two.trans hP
  calc
    _ ≤ P^n+P^n := add_le_add (one_le_pow₀ h₁) h
    _ = P^n*2 := by ring
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hP (by positivity)

set_option maxHeartbeats 4000000 in
private theorem trace_order_cap {P R K A S : ℝ} {b m r : ℕ}
    (hP : 2 ≤ P) (hm : 2 ≤ m)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hRb : R ≤ P^r) (hKb : K ≤ P^r) (hAb : A ≤ P^r) (hSb : S ≤ P^r) :
    let x := (m:ℝ)+1
    let l := Real.log ((m:ℝ)+2)
    let E := Real.exp (3*x^2*l)
    let J := (1+E*R)^(m-b)*(K+A+E*S)
    let H := P^(4*(m+1))*Real.exp (8*x^3)*(3:ℝ)^m
    (2:ℝ)^m*(1+J)*H ≤ P^((r+9)*(m+1))*Real.exp (11*x^3*l) := by
  intro x l E J H
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hlog : 1 ≤ l := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (m:ℝ)+2)).mpr
    have hcast : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [Real.exp_one_lt_three,hcast]
  have hlog₀ := zero_le_one.trans hlog
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
  let D := P^r
  let X := E*P^(r+2)
  have hD₁ : 1 ≤ D := one_le_pow₀ hP₁
  have hDE : 1 ≤ E*D := one_le_mul_of_one_le_of_one_le hE hD₁
  have hX₁ : 1 ≤ X := one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hP₁)
  have hFour : (E*D)*4 ≤ X := by
    have h := pow_le_pow_left₀ zero_le_two hP 2
    calc
      _ ≤ (E*D)*P^2 := mul_le_mul_of_nonneg_left (by norm_num at h ⊢; exact h) (by positivity)
      _ = X := by dsimp only [D,X]; rw [pow_add]; ring
  have hE₀ := zero_le_one.trans hE
  have hRE := mul_le_mul_of_nonneg_left hRb hE₀
  have hSE := mul_le_mul_of_nonneg_left hSb hE₀
  have hD : D ≤ E*D := le_mul_of_one_le_left (zero_le_one.trans hD₁) hE
  have hFac : 1+E*R ≤ X := le_trans (by linarith only [hDE,hRE] : 1+E*R ≤ (E*D)*4) hFour
  have hSum : K+A+E*S ≤ X := le_trans
    (by linarith only [hKb.trans hD,hAb.trans hD,hSE,hDE] : K+A+E*S ≤ (E*D)*4) hFour
  have hJ : J ≤ X^(m+1) := by
    rw [pow_succ]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hFac (m-b)).trans
      (pow_le_pow_right₀ hX₁ (Nat.sub_le _ _))) hSum (by positivity) (by positivity)
  have hTwice : 1+J ≤ 2*X^(m+1) := by linarith only [hJ,one_le_pow₀ (n := m+1) hX₁]
  have hMain : (2:ℝ)^m*(1+J) ≤ (P*X)^(m+1) := calc
    _ ≤ (2:ℝ)^m*(2*X^(m+1)) := mul_le_mul_of_nonneg_left hTwice (by positivity)
    _ = (2:ℝ)^(m+1)*X^(m+1) := by rw [pow_succ (2:ℝ)]; ring
    _ ≤ (P*X)^(m+1) := by
      rw [mul_pow P X (m+1)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hP _) (pow_nonneg (zero_le_one.trans hX₁) _)
  have hXpow : (P*X)^(m+1) = P^((r+3)*(m+1))*Real.exp (3*x^3*l) := by
    have heq : P*X = P^(r+3)*E := by dsimp only [X]; rw [pow_succ P (r+2)]; ring
    rw [heq,mul_pow,← pow_mul]
    congr 1
    dsimp only [E]
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [x]
    push_cast
    ring
  have hThree : (3:ℝ)^m ≤ P^(2*(m+1)) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ zero_le_two hP 2)) m).trans
      (pow_le_pow_right₀ (one_le_pow₀ hP₁) (Nat.le_succ m))
  have hHz : 0 ≤ H := by dsimp only [H]; positivity
  calc
    _ ≤ (P*X)^(m+1)*H := mul_le_mul_of_nonneg_right hMain hHz
    _ ≤ (P^((r+3)*(m+1))*Real.exp (3*x^3*l))*
          (P^(4*(m+1))*Real.exp (8*x^3)*P^(2*(m+1))) := by
      rw [hXpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hThree (by positivity)) (by positivity)
    _ = P^((r+9)*(m+1))*Real.exp (3*x^3*l+8*x^3) := by
      rw [Real.exp_add,show (r+9)*(m+1) = (r+3)*(m+1)+4*(m+1)+2*(m+1) by ring,
        pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ x^3 by positivity)])) (by positivity)

set_option maxHeartbeats 19000000 in
/-- The same two mass projections used in Dz and in u=z+QρG₁. The low
constant depends on the fixed order b and its background budget. At
order m the physical high background occurs once, times the low source. -/
theorem exists_massSolenoidal_trace_of_sound_background (b a₀ : ℕ) (hb : 2 ≤ b) :
    ∃ a : ℕ, ∀ {T P : ℝ}, 0 < T → 2 ≤ P → ∀ m : ℕ, b ≤ m →
    ∀ (c γ : SpaceTime → ℝ) (v : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let μ (t : I) := massMeasure (fun x => ρ (t,x))
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (D : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G D
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (Q : List Space → Trace T SpatialL2), (∀ t, HasSpatialWeakDerivativesTo m (fun l => Q l t)) →
    ∃ V : List Space → Trace T SpatialL2,
      (∀ t : I, HasSpatialWeakDerivativesTo m (fun l => V l t)) ∧
      (∀ t : I, ∃ J : SpatialL2 →L[ℝ] Fields (μ t),
        (∀ y : SpatialL2, (J y : Space → Space) =ᵐ[μ t] y) ∧
        J (V [] t) = J (Q [] t)-projection (μ t) (J (Q [] t))) ∧
      (∀ t : I, (t:ℝ) = 0 → Q [] t = 0 → V [] t = 0) ∧
      let W (l : List Space) := Q l-V l
      let F₀ := ‖spatialSobolevTraceSize Q b‖
      let F₁ := ‖spatialSobolevTraceSize Q m‖
      let K := P^(a*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))
      max ‖spatialSobolevTraceSize V b‖ ‖spatialSobolevTraceSize W b‖ ≤ P^a*F₀ ∧
      max ‖spatialSobolevTraceSize V m‖ ‖spatialSobolevTraceSize W m‖ ≤ K*(F₁+B m*F₀) := by
  obtain ⟨C,hC,hTrace⟩ := exists_massProjection_sharp_trace_bounds
  obtain ⟨C₀,hC₀,hLowDensity⟩ := exists_densityOperator_fixedDerivativeCap
  let e := Real.exp (8*((b:ℝ)+3)^3)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (max (12*C) (C₀*e)) (by norm_num : (1:ℝ) < 2)
  let p := s+4*(b+3)+a₀
  let q := (b+p+2)*b+3
  let r := b+p+q+s+5
  refine ⟨r+9,?_⟩
  intro T P hT hP m hbm c γ v I ρ μ hRange U G D hU hG hU₀ hG₀ hv hc hγ
    B hLowBudget Q hQ
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_lt_two.trans_le hP
  have hCpos (t : I) (x : Space) := (inv_pos.mpr hP₀).trans_le (hRange t x).1
  have hρ (t : I) : ContDiff ℝ ∞ (fun x => ρ (t,x)) := (hc t).inv fun x => (hCpos t x).ne'
  have hρRange (t : I) (x : Space) : P⁻¹ ≤ ρ (t,x) ∧ ρ (t,x) ≤ P := by
    refine ⟨(inv_le_inv₀ hP₀ (hCpos t x)).mpr (hRange t x).2,?_⟩
    simpa only [ρ,inv_inv] using (inv_le_inv₀ (hCpos t x) (inv_pos.mpr hP₀)).mpr (hRange t x).1
  let A (t : I) (l : List Space) := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
  let Lρ : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
  have hBounded : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) => densityOperator (fun x => ρ (t,x))) := by
    let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
    have hf (t : I) : ContDiff ℝ ∞ (f t) := energyPairMap.contDiff.comp
      (((hc t).sub contDiff_const).prodMk (hv t))
    have hj := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m)
      (le_max_left (m+2) (b+4)) U f hf hU hU₀
    have hc' := hj.map (WithLp.fstL 2 ℝ ℝ Space) hf
    change HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)-1) at hc'
    have hcAll : HasContinuousBoundedSpatialDerivativesTo m (fun (t : I) x => c (t,x)) := by
      simpa only [sub_add_cancel] using hc'.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
        (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
    have hr := hcAll.inv (inv_pos.mpr hP₀) hc (fun t x => (hRange t x).1)
    exact hr.map Lρ hρ
  have hSmooth (t : I) (l : List Space) : ContDiff ℝ ∞ (A t l) := contDiffOn_univ.mp
    (orderedDerivative_contDiffOn isOpen_univ l (Lρ.contDiff.comp (hρ t)).contDiffOn)
  have hAs (t : I) (l : List Space) (hl : l.length ≤ m) :
      MemLp (A t l) ∞ (volume : Measure Space) := by
    obtain ⟨F,_,hF⟩ := hBounded l hl
    apply memLp_top_of_bound (hSmooth t l).continuous.aestronglyMeasurable ‖F t‖
    exact Eventually.of_forall fun x => (congrArg norm (hF t x)).symm.trans_le ((F t).norm_coe_le_norm x)
  have hCs (t : I) (l : List Space) (hl : l.length < m) :
      ContDiff ℝ 1 (A t l) ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ (A t l) x‖ ≤ D := by
    choose F _ hF using fun i : Fin 3 => hBounded (axis i::l) (by simp only [List.length_cons]; omega)
    refine ⟨(hSmooth t l).of_le (by simp),∑ i, ‖F i t‖,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
    intro x
    apply (opNorm_le_sum_axis _).trans
    apply Finset.sum_le_sum
    intro i _
    change ‖A t (axis i::l) x‖ ≤ ‖F i t‖
    exact (congrArg norm (hF i t x)).symm.trans_le ((F i t).norm_coe_le_norm x)
  have hAt (l : List Space) (hl : l.length ≤ m) (s : I) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝 s, ∀ x, ‖A t l x-A s l x‖ ≤ ε := by
    obtain ⟨F,hF,hRep⟩ := hBounded l hl
    filter_upwards [Metric.tendsto_nhds.mp (hF.tendsto s) ε hε] with t ht
    intro x
    change ‖orderedDerivative l _ x-orderedDerivative l _ x‖ ≤ ε
    rw [← hRep t x,← hRep s x,← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := F t) (g := F s) x).trans ht.le
  obtain ⟨V,hV,hProj,hZero,hEst⟩ := hTrace hT (inv_pos.mpr hP₀) hb hbm ρ hρ hρRange hAs hCs hAt Q hQ
  refine ⟨V,hV,hProj,hZero,?_⟩
  intro W F₀ F₁ K
  have hF₀ : 0 ≤ F₀ := norm_nonneg _
  have hF₁ : 0 ≤ F₁ := norm_nonneg _
  have hFixed := pressureBackground_derivative_norms_of_SobolevTrace (b+2) U G D
    (fun t l s hl => hU t l s (hl.trans_le (le_max_right (m+2) (b+4))))
    (fun t l s hl => hG t l s (hl.trans_le (le_max_right (m+1) (b+3)))) hU₀ hG₀ hv hc hγ
  have hHigh := pressureBackground_derivative_norms_of_SobolevTrace m U G D
    (fun t l s hl => hU t l s (hl.trans_le (le_max_left (m+2) (b+4))))
    (fun t l s hl => hG t l s (hl.trans_le (le_max_left (m+1) (b+3)))) hU₀ hG₀ hv hc hγ
  let N₀ := (3:ℝ)^(b+2)*B (b+2)
  let N₁ := (3:ℝ)^m*B m
  let d (j : ℕ) := P^(4*(j+1))*Real.exp (8*((j:ℝ)+1)^3)
  have hB₀ : 1 ≤ B (b+2) := hFixed.1
  have hB₁ : 1 ≤ B m := hHigh.1
  have hN₀ : 0 < N₀ := mul_pos (by positivity) (zero_lt_one.trans_le hB₀)
  have hN₁ : 0 < N₁ := mul_pos (by positivity) (zero_lt_one.trans_le hB₁)
  have hd (k : ℕ) : 0 < d k := mul_pos (pow_pos hP₀ _) (Real.exp_pos _)
  let L := C₀*(d (b+2)*N₀)
  let H := d m*N₁
  have hL : 0 ≤ L := (mul_pos hC₀ (mul_pos (hd _) hN₀)).le
  have hH : 0 ≤ H := (mul_pos (hd _) hN₁).le
  have hLo (t : I) (w : List (Fin 3)) (hn : w ≠ []) (hw : w.length ≤ b) :
      ∀ᵐ x ∂(volume : Measure Space), ‖coordinateJet (fun y => ρ (t,y)) w x‖ ≤ L := by
    have hData := (hFixed.2 t).2.1
    obtain ⟨hr,hm,_,hl⟩ := inverseSoundDensity_coefficient_bounds (b := b+2) (m := b+2) hP
      (by omega) le_rfl (hRange t) (hc t) hN₀ hN₀ (fun j hj => (hData j hj).1)
      (fun j hj => (hData j hj).2) (fun j hj => (hData j hj).2)
    have hCap := hLowDensity (b := b) (ρ := fun x => ρ (t,x)) (mul_pos (hd _) hN₀).le hr
      (fun z hz => ⟨hm _ (by simpa only [List.length_map] using hz),hl z hz⟩) w hn hw
    apply Eventually.of_forall
    intro x
    let A₀ : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
    have he : orderedDerivative (w.map axis) (densityOperator (fun y => ρ (t,y))) x =
        A₀ (coordinateJet (fun y => ρ (t,y)) w x) :=
      orderedDerivative_map isOpen_univ _ A₀ (hρ t).contDiffOn (mem_univ x)
    have hx := hCap x
    rw [he] at hx
    change ‖coordinateJet (fun y => ρ (t,y)) w x • (1:Space →L[ℝ] Space)‖ ≤ L at hx
    simpa only [norm_smul,norm_one,mul_one] using hx
  have hHi (t : I) (w : List (Fin 3)) (hn : w ≠ []) (hw : w.length ≤ m) :
      eLpNorm (coordinateJet (fun y => ρ (t,y)) w) 2 volume ≤ ENNReal.ofReal H := by
    have hData := (hHigh.2 t).2.1
    obtain ⟨_,hm,_,hh⟩ := inverseSoundDensity_coefficient_bounds (b := m) (m := m) hP
      (by omega) le_rfl (hRange t) (hc t) hN₁ hN₁ (fun j hj => (hData j hj).1)
      (fun j hj => (hData j hj).2) (fun j hj => (hData j hj).2)
    have hNorm := ENNReal.ofReal_le_ofReal (hh w hw)
    have hMem := hm (w.map axis) (by simpa only [List.length_map] using hw)
    rw [ofReal_lpNorm hMem] at hNorm
    have hOff : orderedDerivative (w.map axis) (fun y => ρ (t,y)-1) =
        coordinateJet (fun y => ρ (t,y)) w := by
      funext x
      rw [orderedDerivative_sub isOpen_univ _ (hρ t).contDiffOn contDiffOn_const (mem_univ x),
        orderedDerivative_const_nonempty (1:ℝ) _ (fun h => hn (List.map_eq_nil_iff.mp h))]
      exact sub_zero _
    change eLpNorm (orderedDerivative (w.map axis) (fun y => ρ (t,y)-1)) 2 volume ≤
      ENNReal.ofReal H at hNorm
    rwa [hOff] at hNorm
  obtain ⟨hVl,hWl,hVh,hWh,_⟩ := hEst hL hH hLo hHi
  let A₀ := (P⁻¹+P)/P⁻¹
  let K₀ := (1+(2:ℝ)^b*L/P⁻¹)^b*A₀
  let x := (m:ℝ)+1
  let l := Real.log ((m:ℝ)+2)
  let E := Real.exp (3*x^2*l)
  let R := L/P⁻¹
  let S := 12*C*K₀/P⁻¹
  let J := (1+E*R)^(m-b)*(K₀+A₀+E*S)
  let Hfac := d m*(3:ℝ)^m
  have hAeq : A₀ = 1+P^2 := by dsimp only [A₀]; field_simp
  have hAz : 0 ≤ A₀ := hAeq ▸ (by positivity)
  have hKz : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hRz : 0 ≤ R := by dsimp only [R]; positivity
  have hSz : 0 ≤ S := by dsimp only [S]; positivity
  have heq : d (b+2) = P^(4*(b+3))*e := by dsimp only [d,e]; push_cast; ring_nf
  have hCe := hs.le.trans (pow_le_pow_left₀ zero_le_two hP s)
  have hLb : L ≤ P^p := calc
    _ = (C₀*e)*P^(4*(b+3))*N₀ := by rw [show L = C₀*(d (b+2)*N₀) from rfl,heq]; ring
    _ ≤ (P^s*P^(4*(b+3)))*P^a₀ := mul_le_mul
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCe) (by positivity)) hLowBudget hN₀.le (by positivity)
    _ = _ := by dsimp only [p]; rw [pow_add,pow_add]
  have hAb : A₀ ≤ P^3 := hAeq ▸ one_add_le_next_pow hP (le_refl (P^2))
  have hRb₀ : R ≤ P^(p+1) := calc
    _ = L*P := by simp [R,div_eq_mul_inv]
    _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right hLb hP₀.le
  have hFactor : 1+(2:ℝ)^b*L/P⁻¹ ≤ P^(b+p+2) := by
    have h' : (2:ℝ)^b*L/P⁻¹ ≤ P^(b+p+1) := calc
      _ = (2:ℝ)^b*R := by dsimp only [R]; ring
      _ ≤ P^b*P^(p+1) := mul_le_mul (pow_le_pow_left₀ zero_le_two hP b) hRb₀ hRz (by positivity)
      _ = _ := by rw [← pow_add]; congr 1
    exact one_add_le_next_pow hP h'
  have hKb : K₀ ≤ P^q := calc
    _ ≤ (P^(b+p+2))^b*P^3 := mul_le_mul (pow_le_pow_left₀ (by positivity) hFactor _) hAb hAz (by positivity)
    _ = _ := by dsimp only [q]; rw [← pow_mul,← pow_add]
  have hSb : S ≤ P^(s+q+1) := calc
    _ = (12*C*K₀)*P := by simp only [S,div_eq_mul_inv,inv_inv]
    _ ≤ (P^s*P^q)*P := mul_le_mul_of_nonneg_right
      (mul_le_mul ((le_max_left _ _).trans hCe) hKb hKz (by positivity)) hP₀.le
    _ = _ := by rw [pow_succ P (s+q),pow_add P s q]
  have hCap := trace_order_cap (b := b) (m := m) (r := r) hP (hb.trans hbm)
    hRz hKz hAz hSz (hRb₀.trans (pow_le_pow_right₀ hP₁ (by dsimp [r]; omega)))
    (hKb.trans (pow_le_pow_right₀ hP₁ (by dsimp [r]; omega)))
    (hAb.trans (pow_le_pow_right₀ hP₁ (by dsimp [r]; omega)))
    (hSb.trans (pow_le_pow_right₀ hP₁ (by dsimp [r]; omega)))
  have hJid : (1+E*L/P⁻¹)^(m-b)*(K₀+A₀+E/P⁻¹*(12*C*K₀)) = J := by
    dsimp only [J,R,S]; ring
  have hLoBoth : max ‖spatialSobolevTraceSize V b‖ ‖spatialSobolevTraceSize W b‖ ≤
      ((2:ℝ)^b*(1+K₀))*F₀ := by
    rw [mul_assoc]
    exact max_le (hVl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hF₀) (by positivity))) hWl
  have hSmall : (2:ℝ)^b*(1+K₀) ≤ P^(r+9) := calc
    _ ≤ P^b*P^(q+1) := mul_le_mul (pow_le_pow_left₀ zero_le_two hP _) (one_add_le_next_pow hP hKb)
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hP₁ (by dsimp [r]; omega)
  have hBpos := zero_le_one.trans hB₁
  have hSum : 0 ≤ F₁+H*F₀ := by positivity
  have hBig : max ‖spatialSobolevTraceSize V m‖ ‖spatialSobolevTraceSize W m‖ ≤
      ((2:ℝ)^m*(1+J))*(F₁+H*F₀) := by
    rw [mul_assoc,← hJid]
    exact max_le (hVh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hSum) (by positivity))) hWh
  have hFac : 1 ≤ Hfac := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁)
      (Real.one_le_exp_iff.mpr (by positivity))) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  have hJz : 0 ≤ J := by dsimp only [J,E]; positivity
  have hSrc : F₁+H*F₀ ≤ Hfac*(F₁+B m*F₀) := by
    have heH : H = Hfac*B m := by dsimp only [H,N₁,Hfac]; ring
    rw [heH]
    nlinarith only [le_mul_of_one_le_left hF₁ hFac]
  refine ⟨hLoBoth.trans (mul_le_mul_of_nonneg_right hSmall hF₀),hBig.trans ?_⟩
  calc
    _ ≤ ((2:ℝ)^m*(1+J))*(Hfac*(F₁+B m*F₀)) := mul_le_mul_of_nonneg_left hSrc (by positivity)
    _ = ((2:ℝ)^m*(1+J)*Hfac)*(F₁+B m*F₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCap (by positivity)

end ChaplyginBlowup.Acoustic
