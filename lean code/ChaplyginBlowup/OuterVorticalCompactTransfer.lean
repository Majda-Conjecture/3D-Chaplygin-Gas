import ChaplyginBlowup.OuterInitialVorticity
import ChaplyginBlowup.CompactConstruction
import ChaplyginBlowup.QuantitativeCompactFamily

/-! Fixed-center initial vorticity and the finite-propagation gluing of
Section 7. Both the exterior initial trace and the compact cutoff size
are evaluated on the trace of the very same reference solution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

namespace ChaplyginBlowup

theorem center_velocity_eq_zero_of_odd_layers {u : Flow} {T : ℝ} (v : ℕ → Flow)
    (hOdd : ∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, ∀ x, (v n).v t (-x) = -(v n).v t x)
    (hLim : ∀ t ∈ Ico 0 T, Tendsto (fun n => (v n).v t 0) atTop (𝓝 (u.v t 0))) :
    ∀ t ∈ Ico 0 T, u.v t 0 = 0 := by
  intro t ht
  apply tendsto_nhds_unique (hLim t ht)
  apply (tendsto_const_nhds (x := (0:Space))).congr'
  filter_upwards [hOdd t ht] with n hn
  have h := hn (0:Space)
  rw [neg_zero] at h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun y : Space => y i) h
  change ((v n).v t 0) i = -((v n).v t 0) i at hi
  change (0:ℝ) = _
  linarith only [hi]

/-- Actual finite propagation applied after the odd exact layers have been
read in the limiting flow. This constructs the compact data and returns the
regularity, maximality, and blowup of their own solution. -/
theorem Gluing.compact_flow_from_odd_reference_layers {u e : Flow} {s T S R : ℝ} {B : ℝ≥0∞}
    (v : ℕ → Flow) (hu : SolvesOn u T) (hEnd : EndpointState u T) (hPeak : OriginBlowup u T)
    (hOdd : ∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, ∀ x, (v n).v t (-x) = -(v n).v t x)
    (hLim : ∀ t ∈ Ico 0 T, Tendsto (fun n => (v n).v t 0) atTop (𝓝 (u.v t 0)))
    (he : SolvesOn e S) (hTS : T < S)
    (hExt : ∀ t ∈ Ico 0 T, ∀ x, ‖e.v t x‖ ≤ 1 ∧ 1/2 ≤ e.ρ t x ∧ e.ρ t x ≤ 3/2)
    (hR : 8*(1+3*T) < R) (hTrace : e.trace = compactExteriorData R u.trace)
    (hSize : dataSize s (compactReferenceData R u.trace) ≤ B) :
    ∃ w : Flow, w.trace = compactReferenceData R u.trace ∧ SolvesOn w T ∧
      InitialDataConditions w.trace ∧ dataSize s w.trace ≤ B ∧ w.SobolevRegularity s T ∧
      EndpointState w T ∧ OriginBlowup w T ∧ MaximalFrom w w.trace T ∧ GradientBlowup w T := by
  have hv := hu.initial_curl_ne_zero_of_center_blowup (center_velocity_eq_zero_of_odd_layers v hOdd hLim) hPeak
  obtain ⟨w,hData,hw,hInit,hSize',hReg,hE,hO⟩ := compact_construction_of_exterior hu he hTS
    hEnd hExt hR hTrace hv hPeak hSize
  exact ⟨w,hData,hw,hInit,hSize',hReg,hE,hO,maximalFrom_of_originBlowup rfl hw hO,
    gradientBlowup_of_origin hw hO⟩

/-- The uniform initial-size constant and the Mach threshold precede the
choice of the fixed-Mach reference and exterior. The radius may depend on
that choice. -/
theorem quantitative_of_odd_reference_and_exterior_family {s η B μ₀ : ℝ}
    (hη : 0 < η) (hB : 0 < B) (hμ₀ : 0 < μ₀)
    (construct : ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∃ (u e : Flow) (v : ℕ → Flow) (T S R : ℝ),
        SolvesOn u T ∧ EndpointState u T ∧ OriginBlowup u T ∧
        (∀ t ∈ Ico 0 T, ∀ᶠ n in atTop, ∀ x, (v n).v t (-x) = -(v n).v t x) ∧
        (∀ t ∈ Ico 0 T, Tendsto (fun n => (v n).v t 0) atTop (𝓝 (u.v t 0))) ∧
        SolvesOn e S ∧ T < S ∧
        (∀ t ∈ Ico 0 T, ∀ x, ‖e.v t x‖ ≤ 1 ∧ 1/2 ≤ e.ρ t x ∧ e.ρ t x ≤ 3/2) ∧
        8*(1+3*T) < R ∧ e.trace = Gluing.compactExteriorData R u.trace ∧
        dataSize s (Gluing.compactReferenceData R u.trace) ≤ ENNReal.ofReal (B*μ^(1/(1+η))) ∧
        T ≤ μ⁻¹) : Quantitative s η := by
  apply quantitative_of_compact_family hη hB hμ₀
  intro μ hμ hSmall
  obtain ⟨u,e,v,T,S,R,hu,hEnd,hPeak,hOdd,hLim,he,hTS,hExt,hR,hTrace,hSize,hLife⟩ :=
    construct μ hμ hSmall
  obtain ⟨w,_,hw,hInit,hSize',hReg,hE,hO,_,_⟩ := Gluing.compact_flow_from_odd_reference_layers
    v hu hEnd hPeak hOdd hLim he hTS hExt hR hTrace hSize
  exact ⟨w,T,hw,hInit,hSize',hReg,hE,hO,hLife⟩

end ChaplyginBlowup
