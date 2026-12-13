import ChaplyginBlowup.SeedSelectedRayTimeGrades

/-! The leading ray of the finite-profile construction, on its own base flow.
The constants precede the Mach number, the seed scale and the finite order. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem exists_actualSeed_amplitude_time_grades (b : ℕ) :
    ∃ τ₀ μ₀ speed A Q At Qt B R P r M Mt C : ℝ,
    0 < τ₀ ∧ 0 < μ₀ ∧ 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧
      1 ≤ P ∧ 0 < r ∧ 0 < M ∧ 0 < Mt ∧ 0 < C ∧
    ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → τ ≤ τ₀ → 0 < μ → μ ≤ μ₀ → ∀ N : ℕ, 2 ≤ N →
      ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
        (V : ℕ → SoundProfile) (J : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V J ∧
      let I := Icc (0:ℝ) (τ/μ)
      let S := I ×ˢ (univ : Set Space)
      ∀ (t : I) i, i ≤ b → SpatialGevreyL2
        (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) a (t,x))
        (C*(X^1000)^b*μ^(if i = 0 then 1 else 2)) (C*X^1000) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,B,R,P,r,M,Mt,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hB,hR,hP,hr,hM,hMt,choose⟩ :=
    exists_preparedFiniteSeedHistory_with_ray
  obtain ⟨H,D,hH,hD,grades⟩ := PreparedFiniteSeedHistory.amplitude_time_grades b
    (speed := speed) (At := At) (Qt := Qt) hA hQ hB hR hP hr hM hMt
  let I₀ := ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖
  let L := ∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖
  let c₀ := 1+(2:ℝ)^b*(I₀*H)
  let c₁ := (2:ℝ)^b*L*H*(4*(8:ℝ)^b)
  let k := c₀+c₁*(D+Q)
  have hi₀ : 0 ≤ I₀ := norm_nonneg (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc₀ : 1 ≤ c₀ := le_add_of_nonneg_right (by positivity)
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hk : 1 ≤ k := hc₀.trans (le_add_of_nonneg_right (mul_nonneg hc₁ (add_nonneg hD.le hQ.le)))
  let C := 1+k^b*A+(8:ℝ)^b*(D+Q)
  have kb := mul_nonneg (pow_nonneg (zero_le_one.trans hk) b) hA.le
  have eb : 0 ≤ (8:ℝ)^b*(D+Q) := by positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [kb,eb]
  refine ⟨τ₀,min μ₀ 1,speed,A,Q,At,Qt,B,R,P,r,M,Mt,C,hτ₀,lt_min hμ₀ zero_lt_one,hs,hA,hQ,
    hAt,hQt,hB,hR,hP,hr,hM,hMt,hC,?_⟩
  intro X hX τ μ hτ τb hμ μb N hN
  obtain ⟨w,φ,m,a,P₂,V,J,hist,flow,inv,_,_,_,_,_,_,_,_,ray,_⟩ :=
    choose X hX hτ τb hμ (μb.trans (min_le_left _ _)) N hN
  refine ⟨w,φ,m,a,P₂,V,J,hist,?_⟩
  intro I S t i ib
  have raw := grades hX hτ hμ (μb.trans (min_le_right _ _)) hist (fun z hz => (ray z hz).2) t i ib
  let x := X^1000
  have hx : 1 ≤ x := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX)
  have hx₀ := zero_le_one.trans hx
  let rad := max D (Q*x)
  have shrink : rad ≤ (D+Q)*x := max_le
    ((le_add_of_nonneg_right hQ.le).trans (le_mul_of_one_le_right (add_nonneg hD.le hQ.le) hx))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hx₀)
  let K := 1+(2:ℝ)^b*(I₀*H+L*H*(4*((8:ℝ)^b*rad)))
  have Kform : K = c₀+c₁*rad := by dsimp only [K,c₀,c₁]; ring
  have R₀ : 0 ≤ rad := hD.le.trans (le_max_left _ _)
  have K₀ : 0 ≤ K := Kform.ge.trans' (add_nonneg (zero_le_one.trans hc₀) (mul_nonneg hc₁ R₀))
  have Kx : K ≤ k*x := calc
    K = c₀+c₁*rad := Kform
    _ ≤ c₀*x+c₁*((D+Q)*x) := add_le_add (le_mul_of_one_le_right (zero_le_one.trans hc₀) hx)
      (mul_le_mul_of_nonneg_left shrink hc₁)
    _ = k*x := by dsimp only [k]; ring
  have powers : K^i ≤ k^b*x^b := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ K₀ Kx i).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hk hx) ib)
  have size : K^i*A ≤ C*x^b := calc
    K^i*A ≤ (k^b*x^b)*A := mul_le_mul_of_nonneg_right powers hA.le
    _ = (k^b*A)*x^b := by ring
    _ ≤ C*x^b := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [eb]) (pow_nonneg hx₀ _)
  have radius : (8:ℝ)^i*rad ≤ C*x := calc
    _ ≤ (8:ℝ)^b*((D+Q)*x) := mul_le_mul (pow_le_pow_right₀ (by norm_num) ib) shrink R₀ (by positivity)
    _ = ((8:ℝ)^b*(D+Q))*x := by ring
    _ ≤ C*x := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [kb]) hx₀
  exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg (pow_nonneg K₀ _) hA.le) (pow_nonneg hμ.le _))
    (mul_nonneg (by positivity) R₀) (mul_le_mul_of_nonneg_right size (pow_nonneg hμ.le _)) radius raw

end ChaplyginBlowup.Seed
