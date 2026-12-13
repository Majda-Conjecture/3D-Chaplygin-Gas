import ChaplyginBlowup.SeedPhysicalProfileSliceRates

/-! A common spatial radius and an angular factorial for the four physical
contributions to the second transverse force. All costs are polynomials of
the seed scale and independent of the Mach number. -/
noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed

def secondTransverseDataScale (D R H Z : ℝ) : ℝ := 1+D+R+H+4*Z

def secondTransverseForceAmplitude (b : ℕ) (G H M Y Z : ℝ) : ℝ :=
  let t := (2:ℝ)^b
  let a := (1+16*Z)*Z
  let e := ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖
  let p := ‖(lsmul ℝ ℝ (E := Space)).flip‖
  let n := ‖innerSL ℝ (E := Space)‖
  let v := ‖WithLp.sndL 2 ℝ ℝ Space‖
  G*(1+Y)*Z+((3*(t*e*(12*Y*a)*Z)+3*(t*p*a*(t*(n*M*Z))))+
    (1+v)*H+t*(p*(16*Z^2)*(t*(n*M*(v*H)))))

theorem second_transverse_force_radii {D R H Z : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H) (hZ : 0 ≤ Z) :
    let Y := secondTransverseDataScale D R H Z
    1 ≤ Y ∧ 8*max D (4*Z) ≤ 8*Y ∧ H ≤ 8*Y ∧ 2*(2*max (max R H) (4*Z)) ≤ 8*Y ∧
      2*(4*max R (4*Z)) ≤ 8*Y := by
  intro Y
  have one : 1 ≤ Y := by dsimp only [Y,secondTransverseDataScale]; linarith
  have h : D ≤ Y ∧ R ≤ Y ∧ H ≤ Y ∧ 4*Z ≤ Y := by
    dsimp only [Y,secondTransverseDataScale]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have rg := max_le h.1 h.2.2.2
  have rm := max_le (max_le h.2.1 h.2.2.1) h.2.2.2
  have rf := max_le h.2.1 h.2.2.2
  exact ⟨one,by linarith only [rg],by linarith only [one,h.2.2.1],by linarith only [one,rm],by linarith only [rf]⟩

theorem second_transverse_force_budget {D R H G M Z : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hZ : 0 ≤ Z) (b i j : ℕ) (hi : i ≤ b) :
    let Y := secondTransverseDataScale D R H Z
    let a := (1+16*Z)*Z
    let e := ‖ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)‖
    let p := ‖(lsmul ℝ ℝ (E := Space)).flip‖
    let n := ‖innerSL ℝ (E := Space)‖
    let v := ‖WithLp.sndL 2 ℝ ℝ Space‖
    let t := (2:ℝ)^i
    let cost (k : ℕ) := Z*(4*Z)^k*(k.factorial:ℝ)^2
    let W := (16*Z)^j*(j.factorial:ℝ)^2
    let Rg := max D (4*Z)
    let Rv := max R (4*Z)
    G*(1+Rg)*cost j+
      ((3*(t*e*(12*Rv*a)*Z)*W+3*(t*p*a*(t*(n*M*Z)))*W)+
        (if j=0 then (1+v)*H else 0)+t*(p*cost (j+1)*(t*(n*M*(v*H))))) ≤
        secondTransverseForceAmplitude b G H M Y Z*W := by
  intro Y a e p n v t cost W Rg Rv
  let T := (2:ℝ)^b
  have ht : 0 ≤ t := pow_nonneg (by norm_num) _
  have hT : 0 ≤ T := pow_nonneg (by norm_num) _
  have htT : t ≤ T := pow_le_pow_right₀ (by norm_num) hi
  have he : 0 ≤ e := norm_nonneg (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))
  have hp : 0 ≤ p := norm_nonneg (lsmul ℝ ℝ (E := Space)).flip
  have hn : 0 ≤ n := norm_nonneg (innerSL ℝ (E := Space))
  have hv : 0 ≤ v := norm_nonneg (WithLp.sndL 2 ℝ ℝ Space)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have w₀ : 0 ≤ W := mul_nonneg (pow_nonneg (by positivity) _) (sq_nonneg _)
  have gR : Rg ≤ Y := max_le (by dsimp only [Y,secondTransverseDataScale]; linarith)
    (by dsimp only [Y,secondTransverseDataScale]; linarith)
  have vR : Rv ≤ Y := max_le (by dsimp only [Y,secondTransverseDataScale]; linarith)
    (by dsimp only [Y,secondTransverseDataScale]; linarith)
  have c₀ (k : ℕ) : 0 ≤ cost k := by dsimp only [cost]; positivity
  have c : cost j ≤ Z*W := by
    dsimp only [cost,W]
    rw [← mul_assoc]
    gcongr
    linarith
  have shifted : cost (j+1) ≤ (16*Z^2)*W := by
    have fact := factorial_add_sq_le j 1
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one] at fact
    calc
      _ ≤ (Z*(4*Z)^(j+1))*((4:ℝ)^j*(j.factorial:ℝ)^2*4) := mul_le_mul_of_nonneg_left fact (by positivity)
      _ = _ := by dsimp only [W]; rw [pow_succ,show 16*Z = 4*(4*Z) by ring,mul_pow (4:ℝ) (4*Z)]; ring
  have geometry : G*(1+Rg)*cost j ≤ (G*(1+Y)*Z)*W := by
    rw [mul_assoc (G*(1+Y))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right gR 1) hG) c (c₀ j)
      (mul_nonneg hG (by have := hD.trans (le_max_left D (4*Z)); linarith only [this,gR]))
  have slow : 3*(t*e*(12*Rv*a)*Z)*W ≤ 3*(T*e*(12*Y*a)*Z)*W := by gcongr
  have incoming : 3*(t*p*a*(t*(n*M*Z)))*W ≤ 3*(T*p*a*(T*(n*M*Z)))*W := by gcongr
  have average : (if j=0 then (1+v)*H else 0) ≤ (1+v)*H*W := by
    by_cases zero : j=0
    · simp [zero,W]
    · rw [if_neg zero]; positivity
  have mean : t*(p*cost (j+1)*(t*(n*M*(v*H)))) ≤ (T*(p*(16*Z^2)*(T*(n*M*(v*H)))))*W := calc
    _ ≤ T*(p*((16*Z^2)*W)*(T*(n*M*(v*H)))) := by gcongr
    _ = _ := by ring
  exact (add_le_add geometry (add_le_add (add_le_add (add_le_add slow incoming) average) mean)).trans_eq
    (by dsimp only [secondTransverseForceAmplitude,T,a,e,p,n,v]; ring)

end ChaplyginBlowup.Seed
