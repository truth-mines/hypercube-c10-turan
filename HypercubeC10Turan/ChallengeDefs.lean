module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Public Definitions for the Hypercube `C₁₀` Edge Turán Density Formalization

This module contains the exact public definitions shared with `Challenge.lean`:
`QVert`, `flipCoord`, `hypercubeGraph`, `HasC6`, `IsC6Free`, `HasC10`, `IsC10Free`,
`edgeCount`, `edgeDensity`, `extremalEdgeDensity`, and `hypercubeTuranDensity`.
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

end HypercubeC10Turan
