import ChaplyginBlowup.SoundCoordinateEnergy

/-! The Friedrichs equation uses the true differentiated coefficient
and the mollified spatial derivative of the same unknown. The constant
in the binomial commutator bound is independent of the cutoff. -/

noncomputable section

open Finset Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Acoustic

local notation "L²" => HilbertSpatialL2 AcousticFibre

/-- The fixed integer Sobolev norm of a particular outer derivative
word. The low-order Sobolev block stays fixed as the outer order varies. -/
def friedrichsDerivativeBlock (b : ℕ) (u : List Space → L²) (p : List (Fin 3)) : ℝ :=
  Real.sqrt (soundCoordinateEnergy b (fun j => u (j ++ p.map axis)))

private theorem memLp_friedrichsBilinearCoefficient (n : ℕ)
    (B : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (u : List Space → L²) (l : List Space) :
    MemLp (fun x => B (soundMollifiedField n u l x)) ∞ (volume : Measure Space) := by
  let U := soundBoundedMollifier n (u l)
  change MemLp (fun x => B (U x)) ∞ (volume : Measure Space)
  refine memLp_top_of_bound (B.continuous.comp U.continuous).aestronglyMeasurable
    (‖B‖*‖U‖) (Eventually.of_forall fun x => ?_)
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (U.norm_coe_le_norm x) (norm_nonneg B))

/-- The actual product of two smoothed Hilbert-space jets. This also
allows a fixed bilinear form with its arguments exchanged. -/
def friedrichsBilinearProduct (n : ℕ)
    (B : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (u w : List Space → L²) (l k : List Space) : L² :=
  spatialCoefficientL2 (memLp_friedrichsBilinearCoefficient n B u l) (spatialMollifier n (w k))

theorem friedrichsBilinearProduct_ae (n : ℕ)
    (B : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (u w : List Space → L²) (l k : List Space) :
    (friedrichsBilinearProduct n B u w l k : Space → AcousticFibre) =ᵐ[volume]
      fun x => B (soundMollifiedField n u l x) (soundMollifiedField n w k x) := by
  filter_upwards [spatialCoefficientL2_ae (memLp_friedrichsBilinearCoefficient n B u l)
    (spatialMollifier n (w k)),soundMollifiedField_ae n w k] with x hx hw
  change friedrichsBilinearProduct n B u w l k x = _ at hx
  rw [hx,hw]

set_option maxHeartbeats 6600000 in
/-- The fixed-block estimate of Euler/SobolevGevreyProduct.lean,
at revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, with the
three-dimensional Hilbert-space mollifier and bilinear form here. -/
theorem exists_friedrichsBilinear_derivativeBlock_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n b : ℕ, 3 ≤ b → ∀ (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ (B : AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
        (p q l k : List (Fin 3)), l.length+k.length ≤ b →
      ‖friedrichsBilinearProduct n B u w ((l++p).map axis) ((k++q).map axis)‖ ≤
        C*‖B‖*friedrichsDerivativeBlock b u p*friedrichsDerivativeBlock b w q := by
  obtain ⟨C,hC,hSup⟩ := exists_soundMollifiedField_bound_of_coordinateEnergy
  refine ⟨C,hC,?_⟩
  intro n b hb u w hu hw B p q l k hLen
  let P := friedrichsBilinearProduct n B u w ((l++p).map axis) ((k++q).map axis)
  let a := friedrichsDerivativeBlock b u p
  let c := friedrichsDerivativeBlock b w q
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hL2 (z : List Space → L²) (J I : List (Fin 3)) (hJ : J.length ≤ b) :
      ‖spatialMollifier n (z ((J++I).map axis))‖ ≤ friedrichsDerivativeBlock b z I := by
    have h := spatialMollifier_norm_apply_le n (z ((J++I).map axis))
    exact h.trans (by simpa only [friedrichsDerivativeBlock,List.map_append] using
      coordinateJet_norm_le_sqrt_energy (m := b) (fun j => z (j++I.map axis)) J hJ)
  have hUniform (z : List Space → L²) (hz : ∀ j e, IsSpatialWeakDerivative e (z j) (z (e::j)))
      (I J : List (Fin 3)) (hJ : J.length+2 ≤ b) (x : Space) :
      ‖soundMollifiedField n z ((J++I).map axis) x‖ ≤ C*friedrichsDerivativeBlock b z I := by
    have h := hSup n b (fun j => z (j++I.map axis)) (fun j e => hz (j++I.map axis) e) J hJ x
    simpa only [friedrichsDerivativeBlock,soundMollifiedField,List.map_append] using h
  have hPoint (x y : AcousticFibre) : ‖B x y‖ ≤ ‖B‖*‖x‖*‖y‖ :=
    ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
  by_cases hLeft : l.length+2 ≤ b
  · let v := spatialMollifier n (w ((k++q).map axis))
    have hBound : ‖P‖ ≤ (‖B‖*(C*a))*‖v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [friedrichsBilinearProduct_ae n B u w ((l++p).map axis) ((k++q).map axis),
        soundMollifiedField_ae n w ((k++q).map axis)] with x hP hv
      change P x = _ at hP
      change v x = _ at hv
      rw [hP,← hv]
      exact (hPoint _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hUniform u hu p l hLeft x) (norm_nonneg B)) (norm_nonneg (v x)))
    exact (hBound.trans (mul_le_mul_of_nonneg_left (hL2 w k q (by omega)) (by positivity))).trans_eq
      (by ring)
  · have hRight : k.length+2 ≤ b := by omega
    let v := spatialMollifier n (u ((l++p).map axis))
    have hBound : ‖P‖ ≤ (‖B‖*(C*c))*‖v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [friedrichsBilinearProduct_ae n B u w ((l++p).map axis) ((k++q).map axis),
        soundMollifiedField_ae n u ((l++p).map axis)] with x hP hv
      change P x = _ at hP
      change v x = _ at hv
      rw [hP,← hv]
      exact ((hPoint _ _).trans (mul_le_mul_of_nonneg_left (hUniform w hw q k hRight x)
        (mul_nonneg (norm_nonneg B) (norm_nonneg (v x))))).trans_eq (by ring)
    exact (hBound.trans (mul_le_mul_of_nonneg_left (hL2 u l p (by omega)) (by positivity))).trans_eq
      (by ring)

set_option maxHeartbeats 4500000 in
theorem exists_soundFriedrichs_derivativeBlock_product :
    ∃ C : ℝ, 0 < C ∧ ∀ n b : ℕ, 3 ≤ b → ∀ (u w : List Space → L²),
      (∀ l e, IsSpatialWeakDerivative e (u l) (u (e::l))) →
      (∀ l e, IsSpatialWeakDerivative e (w l) (w (e::l))) →
      ∀ (i : Fin 3) (p q l k : List (Fin 3)), l.length+k.length ≤ b → l++p ≠ [] →
      ‖soundMollifiedMultiplier n u (axis i) ((l++p).map axis)
        (spatialMollifier n (w ((k++q).map axis)))‖ ≤
        C*friedrichsDerivativeBlock b u p*friedrichsDerivativeBlock b w q := by
  obtain ⟨C,hC,hProduct⟩ := exists_friedrichsBilinear_derivativeBlock_bound
  refine ⟨2*C,by positivity,?_⟩
  intro n b hb u w hu hw i p q l k hLen hNe
  let J := (l++p).map axis
  let K := (k++q).map axis
  let B := soundPrincipal (axis i)
  have hNe' : J ≠ [] := fun h => hNe (List.map_eq_nil_iff.mp h)
  have he : soundMollifiedMultiplier n u (axis i) J (spatialMollifier n (w K)) =
      friedrichsBilinearProduct n B u w J K := by
    apply Lp.ext
    filter_upwards [soundMollifiedMultiplier_ae n u (axis i) J (spatialMollifier n (w K)),
      soundMollifiedField_ae n w K,friedrichsBilinearProduct_ae n B u w J K] with x hx hk hz
    rw [hx,hk,hz,if_neg hNe',zero_add]
  have hAxis : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
  have hB : ‖B‖ ≤ 2 := (soundPrincipal_norm_le _).trans_eq (by rw [hAxis,mul_one])
  change ‖soundMollifiedMultiplier n u (axis i) J (spatialMollifier n (w K))‖ ≤ _
  rw [he]
  exact (hProduct n b hb u w hu hw B p q l k hLen).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB hC.le) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_eq
        (by simp only [friedrichsDerivativeBlock]; ring))

end ChaplyginBlowup.Seed
