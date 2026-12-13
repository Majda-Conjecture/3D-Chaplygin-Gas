import ChaplyginBlowup.SymmetricSlabTimeGraphWeakEvolution
import ChaplyginBlowup.SymmetricSlabTraceTimeGraph
import ChaplyginBlowup.TimeH1Append
import ChaplyginBlowup.TimeTraceOnSubinterval

/-! Join adjacent weak evolutions of one symmetric operator, with its
actual spatial derivatives, initial trace and time L² right-hand side. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 7000000 in
/-- If the two evolutions have been joined at both endpoints, the same
joined trajectory solves the original weak equation with the joined source. -/
theorem IsWeakEvolution.append {T a b d : ℝ} (S : SymmetricSlabCoefficients T K)
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hab : a+b ≤ T) (habd : (a+b)+d ≤ T)
    {m : ℕ} (hm : 0 < m)
    (X : List Space → Trace b L²) (Y : List Space → Trace d L²)
    (hX : ∀ t, HasSpatialWeakDerivativesTo m (fun l => X l t))
    (hY : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t))
    (Fₗ : TimeL2 b L²) (Fᵣ : TimeL2 d L²) (F : TimeL2 (b+d) L²)
    (hFₗ : (F : ℝ → L²) =ᵐ[timeMeasure b] (Fₗ : ℝ → L²))
    (hFᵣ : (fun s : ℝ => F (b+s)) =ᵐ[timeMeasure d] (Fᵣ : ℝ → L²))
    (hXL : (S.onTimeSubinterval ha hab).IsWeakEvolution ⊤ (X [] (leftEndpoint hb.le)) Fₗ
      (traceToLp hb.le (X [])))
    (hYR : (S.onTimeSubinterval (add_nonneg ha hb.le) habd).IsWeakEvolution ⊤
      (Y [] (leftEndpoint hd.le)) Fᵣ (traceToLp hd.le (Y []))) :
    let hEnd : a+(b+d) ≤ T := add_assoc a b d ▸ habd
    let jL := slabTimeEmbedding (a := 0) le_rfl
      (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd.le)
    let jR := slabTimeEmbedding hb.le (show b+d ≤ b+d from le_rfl)
    ∀ Z : List Space → Trace (b+d) L²,
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) →
      (∀ l : List Space, l.length ≤ m → ∀ t, Z l (jL t) = X l t) →
      (∀ l : List Space, l.length ≤ m → ∀ s, Z l (jR s) = Y l s) →
      (S.onTimeSubinterval ha hEnd).IsWeakEvolution ⊤ (X [] (leftEndpoint hb.le)) F
        (traceToLp (add_nonneg hb.le hd.le) (Z [])) := by
  intro hEnd jL jR Z hZ hLeft hRight
  let hB := add_pos hb hd
  let SL := S.onTimeSubinterval ha hab
  let SR := S.onTimeSubinterval (add_nonneg ha hb.le) habd
  let SJ := S.onTimeSubinterval ha hEnd
  have h₀ : ([] : List Space).length ≤ m := Nat.zero_le m
  have h₁ (i : Fin 3) : ([axis i] : List Space).length ≤ m := hm
  obtain ⟨wL,hwL,hRL⟩ := exists_H1_of_weakEvolution_traceDerivatives hb SL (X []) (fun i => X [axis i])
    (fun t i => hX t [] (axis i) hm) Fₗ hXL
  obtain ⟨wR,hwR,hRR⟩ := exists_H1_of_weakEvolution_traceDerivatives hd SR (Y []) (fun i => Y [axis i])
    (fun t i => hY t [] (axis i) hm) Fᵣ hYR
  obtain ⟨g,hGraph,hgL,hgR⟩ := exists_H1_append_of_trace_restrictions hb hd wL wR (Z [])
    (fun t => (hLeft [] h₀ t).trans (congrArg (fun W : Trace b L² => W t) hwL.symm))
    (fun s => (hRight [] h₀ s).trans (congrArg (fun W : Trace d L² => W s) hwR.symm))
  let z (l : List Space) := traceToLp hB.le (Z l)
  have hZL (l : List Space) (hl : l.length ≤ m) :
      (z l : ℝ → L²) =ᵐ[timeMeasure b] (traceToLp hb.le (X l) : ℝ → L²) := by
    have hComp : (Z l).comp jL = X l := ContinuousMap.ext (hLeft l hl)
    have he := traceToLp_comp_slabTimeEmbedding_ae hB.le (b := 0) le_rfl hb.le
      (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd.le) (Z l)
    change (traceToLp hb.le ((Z l).comp jL) : ℝ → L²) =ᵐ[timeMeasure b] fun t => z l (0+t) at he
    rw [hComp] at he
    simpa only [zero_add] using he.symm
  have hZR (l : List Space) (hl : l.length ≤ m) : (fun s : ℝ => z l (b+s)) =ᵐ[timeMeasure d]
      (traceToLp hd.le (Y l) : ℝ → L²) := by
    have hComp : (Z l).comp jR = Y l := ContinuousMap.ext (hRight l hl)
    have he := traceToLp_comp_slabTimeEmbedding_ae hB.le hb.le hd.le le_rfl (Z l)
    change (traceToLp hd.le ((Z l).comp jR) : ℝ → L²) =ᵐ[timeMeasure d] fun s => z l (b+s) at he
    rw [hComp] at he
    exact he.symm
  have hD : ∀ᵐ t ∂timeMeasure (b+d), ∀ i,
      IsSpatialWeakDerivative (axis i) (z [] t) (z [axis i] t) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [traceToLp_ae hB.le (Z []),traceToLp_ae hB.le (Z [axis i])]
      with t h₀ h₁
    change z [] t = Z [] (projIcc 0 (b+d) hB.le t) at h₀
    change z [axis i] t = Z [axis i] (projIcc 0 (b+d) hB.le t) at h₁
    rw [h₀,h₁]
    exact hZ (projIcc 0 (b+d) hB.le t) [] (axis i) hm
  have hActual : ∀ᵐ t ∂timeMeasure (b+d), g t =
      (∑ i, SJ.principalOperator t i (z [axis i] t))+SJ.lower t (z [] t)+F t := by
    apply (ae_timeMeasure_append_iff hb.le hd.le).mpr
    constructor
    · filter_upwards [hgL,hRL,hZL [] h₀,ae_all_iff.mpr (fun i : Fin 3 => hZL [axis i] (h₁ i)),hFₗ]
        with t hg hR hz hzD hf
      change g t = (wL : Graph b L²).snd t at hg
      change z [] t = traceToLp hb.le (X []) t at hz
      change ∀ i : Fin 3, z [axis i] t = traceToLp hb.le (X [axis i]) t at hzD
      change F t = Fₗ t at hf
      change g t = (∑ i, S.principalOperator (a+t) i (z [axis i] t))+S.lower (a+t) (z [] t)+F t
      change (wL : Graph b L²).snd t = (∑ i, S.principalOperator (a+t) i
        (traceToLp hb.le (X [axis i]) t)) + S.lower (a+t) (traceToLp hb.le (X []) t)+Fₗ t at hR
      simp only [hg,hR,hz,hzD,hf]
    · filter_upwards [hgR,hRR,hZR [] h₀,ae_all_iff.mpr (fun i : Fin 3 => hZR [axis i] (h₁ i)),hFᵣ]
        with s hg hR hz hzD hf
      change g (b+s) = (wR : Graph d L²).snd s at hg
      change z [] (b+s) = traceToLp hd.le (Y []) s at hz
      change ∀ i : Fin 3, z [axis i] (b+s) = traceToLp hd.le (Y [axis i]) s at hzD
      change F (b+s) = Fᵣ s at hf
      change g (b+s) = (∑ i, S.principalOperator (a+(b+s)) i (z [axis i] (b+s)))+
        S.lower (a+(b+s)) (z [] (b+s))+F (b+s)
      change (wR : Graph d L²).snd s = (∑ i, S.principalOperator ((a+b)+s) i
        (traceToLp hd.le (Y [axis i]) s)) + S.lower ((a+b)+s) (traceToLp hd.le (Y []) s)+Fᵣ s at hR
      simp only [hg,hR,hz,hzD,hf,add_assoc]
  have hInit : Z [] (leftEndpoint hB.le) = X [] (leftEndpoint hb.le) := by
    have he : jL (leftEndpoint hb.le) = leftEndpoint hB.le := Subtype.ext (zero_add 0)
    simpa only [he] using hLeft [] h₀ (leftEndpoint hb.le)
  have hWeak := IsWeakEvolution.of_timeGraph_and_spatialDerivatives hB SJ (Z []) F g
    (fun i => z [axis i]) hGraph hD hActual
  exact hInit ▸ hWeak

end ChaplyginBlowup.SymmetricSlabCoefficients
