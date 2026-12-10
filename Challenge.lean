module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Hypercube `C₁₀` Edge Turán Density (`π_□(C₁₀) < 27/100 < 1/3 ≤ π_□(C₆)`)

Standalone Lean 4.35.0 challenge statement for Palomar Comparator verification.

For the `n`-dimensional hypercube `Qₙ` (`hypercubeGraph n` on `QVert n := Fin n → Bool`),
let `edgeDensity G = |E(G)| / (n · 2^{n-1})` denote the edge density of a subgraph `G ≤ Qₙ`,
and let `hypercubeTuranDensity P = limsup_{n → ∞} ex(Qₙ, P) / e(Qₙ)`. This challenge specifies:
* Explicit finite-`n` upper bounds on `C₁₀`-free subgraphs of `Qₙ` (`n ≥ 4`), yielding
  `edgeDensity G < 1 / 3` for `n ≥ 1,955,987` and `edgeDensity G < 27 / 100` for
  `n ≥ 6,494,827,315,204`.
* Asymptotic upper bounds `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`.
* Conder's explicit lower bound `1 / 3 ≤ π_□(C₆)` (for all `n ≥ 1`).
* The strict separation `π_□(C₁₀) < π_□(C₆)` and negative resolution `π_□(C₁₀) ≠ π_□(C₆)`
  of Marko Pejić's open question (`arXiv:2608.12237`, Section 4).
-/

@[expose] public section

set_option autoImplicit false

namespace HypercubeC10Turan

/-- Vertices of the `n`-dimensional hypercube `Qₙ`. -/
abbrev QVert (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of hypercube vertex `v`. -/
def flipCoord {n : ℕ} (v : QVert n) (i : Fin n) : QVert n :=
  Function.update v i (!v i)

/-- The `n`-dimensional hypercube graph `Qₙ` on `Fin n → Bool`. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (QVert n) where
  Adj u v := ∃ i : Fin n, v = flipCoord u i
  symm := ⟨fun u _ ⟨i, h⟩ => ⟨i,
    (Eq.symm (funext fun j =>
      if hji : j = i then
        Eq.subst (motive := fun k => flipCoord (flipCoord u i) i k = u k) hji.symm
          (Eq.trans
            (Function.update_self (β := fun _ => Bool) i (!(flipCoord u i i)) (flipCoord u i))
            (Eq.trans
              (congrArg Bool.not (Function.update_self (β := fun _ => Bool) i (!u i) u))
              (Bool.not_not (u i))))
      else
        Eq.trans
          (Function.update_of_ne (β := fun _ => Bool) hji (!(flipCoord u i i)) (flipCoord u i))
          (Function.update_of_ne (β := fun _ => Bool) hji (!u i) u))).trans
      (congrArg (fun w => flipCoord w i) h.symm)⟩⟩
  loopless := ⟨fun u ⟨i, h⟩ =>
    Bool.casesOn (motive := fun b => b = !b → False) (u i)
      (fun h1 => Bool.noConfusion h1)
      (fun h1 => Bool.noConfusion h1)
      (Eq.trans (congrFun h i) (Function.update_self (β := fun _ => Bool) i (!u i) u))⟩

/-- A graph `G` on `Qₙ` contains a 6-cycle `C₆`. -/
def HasC6 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 6 ↪ QVert n, ∀ k : Fin 6, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₆`-free. -/
def IsC6Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC6 G

/-- A graph `G` on `Qₙ` contains a 10-cycle `C₁₀`. -/
def HasC10 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 10 ↪ QVert n, ∀ k : Fin 10, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₁₀`-free. -/
def IsC10Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC10 G

/-- Number of edges of a finite graph `G` on `Qₙ`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Edge density `|E(G)| / (n · 2^{n-1})` of a subgraph `G ≤ Qₙ`. -/
noncomputable def edgeDensity {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℝ :=
  (edgeCount G : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1))

/-- Extremal edge density `ex(Qₙ, P) / e(Qₙ)` in dimension `n` for a hypercube subgraph property `P`. -/
noncomputable def extremalEdgeDensity (P : ∀ {n : ℕ}, SimpleGraph (QVert n) → Prop) (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj), P G ∧ d = edgeDensity G }

/-- Asymptotic hypercube edge Turán density `π_□(P) = limsup_{n → ∞} ex(Qₙ, P) / e(Qₙ)`. -/
noncomputable def hypercubeTuranDensity (P : ∀ {n : ℕ}, SimpleGraph (QVert n) → Prop) : ℝ :=
  Filter.limsup (extremalEdgeDensity P) Filter.atTop

/-- Exact-constant finite-`n` upper bound: for every `n ≥ 4` and every `C₁₀`-free subgraph
`G ≤ Qₙ`, `edgeDensity G ≤ 566231 / 2097152 + 123879 / (n - 3)`. -/
theorem hypercube_c10_edge_density_le_exact_const {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G ≤ (566231 : ℝ) / 2097152 + 123879 / ((n : ℝ) - 3) := by
  sorry

/-- Explicit finite-`n` separation below Conder's `1 / 3` `C₆`-free lower bound: every `C₁₀`-free
subgraph of `Qₙ` with `n ≥ 1955987` satisfies `edgeDensity G < 1 / 3`. -/
theorem hypercube_c10_edge_density_lt_third {n : ℕ} (hn : 1955987 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G < (1 : ℝ) / 3 := by
  sorry

/-- Strict finite-`n` bound below `27 / 100 = 0.27`: every `C₁₀`-free subgraph of `Qₙ` with
`n ≥ 6494827315204` has `edgeDensity G < 27 / 100`. -/
theorem hypercube_c10_edge_density_lt_twenty_seven_hundredths {n : ℕ} (hn : 6494827315204 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G < (27 : ℝ) / 100 := by
  sorry

/-- Exact-constant `ε`-form asymptotic upper bound `π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
theorem hypercube_c10_asymptotic_exact_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC10Free G →
        edgeDensity G < (566231 : ℝ) / 2097152 + ε := by
  sorry

/-- Exact-constant upper bound on the asymptotic hypercube `C₁₀` edge Turán density:
`π_□(C₁₀) ≤ 566231 / 2097152 < 27 / 100`. -/
theorem hypercubeTuranDensity_c10_le :
    hypercubeTuranDensity (@IsC10Free) ≤ (566231 : ℝ) / 2097152 := by
  sorry

/-- Strict upper bound `π_□(C₁₀) < 27 / 100 = 0.27`. -/
theorem hypercubeTuranDensity_c10_lt_twenty_seven_hundredths :
    hypercubeTuranDensity (@IsC10Free) < (27 : ℝ) / 100 := by
  sorry

/-- Conder's lower bound (`1993`): for every `n ≥ 1`, there exists a `C₆`-free subgraph `G ≤ Qₙ`
with `1 / 3 ≤ edgeDensity G`. -/
theorem conder_c6_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj),
      IsC6Free G ∧ (1 : ℝ) / 3 ≤ edgeDensity G := by
  sorry

/-- Conder's lower bound on the asymptotic hypercube `C₆` edge Turán density: `1 / 3 ≤ π_□(C₆)`. -/
theorem hypercubeTuranDensity_c6_ge :
    (1 : ℝ) / 3 ≤ hypercubeTuranDensity (@IsC6Free) := by
  sorry

/-- Strict separation `π_□(C₁₀) < π_□(C₆)` between the asymptotic edge Turán densities of `C₁₀`
and `C₆` in the hypercube. -/
theorem pejic_c10_lt_c6_turan_density :
    hypercubeTuranDensity (@IsC10Free) < hypercubeTuranDensity (@IsC6Free) := by
  sorry

/-- Negative resolution of Marko Pejić's open question (`arXiv:2608.12237`, Section 4):
`π_□(C₁₀) ≠ π_□(C₆)`. -/
theorem pejic_c10_ne_c6_turan_density :
    hypercubeTuranDensity (@IsC10Free) ≠ hypercubeTuranDensity (@IsC6Free) := by
  sorry

end HypercubeC10Turan
