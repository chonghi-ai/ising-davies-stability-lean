import ArrivalHarris

/-! # Select the first outer cube shielding the readout, using only binned clocks -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

abbrev Prefixes (Ω : Type) (d : ℕ) (J h β : ℝ) :=
  ∀ R : ℕ, Ω → Span → Record d J h β R

/-- Clock data with no spins prescribed. -/
structure GoodPrefixes (W : Prefixes Ω d J h β) (t : Ω) : Prop where
  start : ∀ R, W R t origin = clockEmpty _
  clip : ∀ {R U} (hr : R ≤ U) x, W R t x = clockClip _ (clockInclude d hr) (W U t x)
  next : ∀ R (x y : Span), x ≤ y → ∃ w, clockConcat _ (W R t x) w = W R t y
  safe : ∀ R (T : Span), ∀ᶠ U : ℕ in atTop, ∃ hr : R ≤ U, ¬outside hr (W U t T)

variable (W : Prefixes Ω d J h β)

def shield (R : ℕ) (t : Ω) (x : Span) (n : ℕ) :=
  ¬outside (Nat.le_add_right R n) (W (R+n) t x)

/- The exceptional fallback uses just the requested cube. -/
open Classical in
def layer (R : ℕ) (t : Ω) (x : Span) :=
  if h : ∃ n, shield W R t x n then Nat.find h else 0

def solve : Paths Ω d J h β :=
  fun R t x => predict (Nat.le_add_right R (layer W R t x)) (W (R+layer W R t x) t x)

variable {W} {t : Ω}

theorem GoodPrefixes.shielded (hc : GoodPrefixes W t) (R : ℕ) (x : Span) :
    shield W R t x (layer W R t x) := by
  classical
  obtain ⟨U,hr,hx⟩ := (hc.safe R x).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  have he : ∃ n, shield W R t x n := ⟨n,hx⟩
  rw [layer,dite_eq_left he]
  exact Nat.find_spec he

theorem GoodPrefixes.word (hc : GoodPrefixes W t) (R : ℕ) (x : Span) :
    (solve W R t x).1 = W R t x :=
  (hc.clip (Nat.le_add_right R (layer W R t x)) x).symm

open UniformMark in
theorem Schedule.Good.prefixes {S : Schedule d J h β} {ω : Space d} (hg : S.Good ω) :
    GoodPrefixes (fun R t x => (S.cube R t x).1) ω.1 := by
  have hc := hg.2.2.1
  refine ⟨hc.1.start,?_,?_,?_⟩
  · exact fun hr x => congrArg Sigma.fst (hc.1.clip hr x)
  · exact fun R x y h => ⟨_,(hc.1.segment R h).1⟩
  intro R T
  filter_upwards [hc.2 R T] with U hu
  obtain ⟨hr,hn⟩ := hu
  exact ⟨hr,(hn T le_rfl).1⟩

end ClockGrid
end
end IsingStability.Stopped
