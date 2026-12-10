module

public import HypercubeC10Turan.Geometry
public import HypercubeC10Turan.ShardOneTwoEdges
public import HypercubeC10Turan.ShardThreeEdges
public import HypercubeC10Turan.ShardFourEdgesSquaresClawsMatchings
public import HypercubeC10Turan.ShardFourEdgesTwoPaths
public import HypercubeC10Turan.ShardFourEdgesPathFive
public import HypercubeC10Turan.ShardFiveEdgesSquares
public import HypercubeC10Turan.ShardFiveEdgesSpanningLinear
public import HypercubeC10Turan.ShardFiveEdgesPathSixAndSplit
public import HypercubeC10Turan.ShardFiveEdgesPathFiveEdge
public import HypercubeC10Turan.ShardFiveEdgesBranched
public import HypercubeC10Turan.ShardSixEdgesSquares
public import HypercubeC10Turan.ShardSixEdgesLinear
public import HypercubeC10Turan.ShardSixEdgesBranched
public import HypercubeC10Turan.ShardSevenEightEdges

/-!
# Complete `Q₄` Certificate Soundness (`clean_q4_psi_le` and `any_subcube_q4_psi_le`)

Combines `Geometry.lean`, `CertMath.lean`, `CertTablesCheck.lean`, and all 14 pure-kernel
graph-invariant shards to prove:
* `clean_q4_psi_le`: for every subgraph `K ≤ Q₄` whose 8 `Q₃`-facets are `P₅`-clean and which is
  `B₅`-free (`¬ HasB5InQ4 K`), `psiQ4 (q4Mask K) ≤ TARGET_NUM = 1698693`.
* `any_subcube_q4_psi_le`: for EVERY subgraph `K ≤ Q₄` (clean or dirty),
  `psiQ4 (q4Mask K) ≤ TARGET_NUM + G_DIRTY * (dirtyQ3Count4 K + if HasB5InQ4 K then 1 else 0)`,
  where `G_DIRTY = 486807195`.
-/

set_option autoImplicit false
set_option maxRecDepth 64000

@[expose] public section

namespace HypercubeC10Turan


/-- Exact algebraic penalty per dirty `Q₃`-facet or `B₅`-dirty `Q₄` configuration:
`DENOM + 96 * D1_INT + 96 * D2_INT - TARGET_NUM = 486807195`. -/
def G_DIRTY : ℕ := 486807195

/-- Extract the 8-bit pillar mask (edges `24..31`) from a 32-bit `Q₄` mask `m4`. -/
def pillarMask (m4 : ℕ) : ℕ :=
  extractMask m4 [24, 25, 26, 27, 28, 29, 30, 31]

lemma pillarMask_lt (m4 : ℕ) : pillarMask m4 < 256 :=
  extractMask_lt m4 [24, 25, 26, 27, 28, 29, 30, 31]

/-! ## `AutQ 3` Composition, Generators, and `getQ3Ub` Invariance -/

def AutQ.comp {d : ℕ} (gA gB : AutQ d) : AutQ d where
  perm := gA.perm.trans gB.perm
  flip := fun i => xor (gB.flip (gA.perm i)) (gA.flip i)

lemma AutQ.comp_apply {d : ℕ} (gA gB : AutQ d) (v : QVert d) :
    (gA.comp gB).apply v = gA.apply (gB.apply v) := by
  ext i
  simp only [AutQ.comp, AutQ.apply, Equiv.trans_apply]
  cases v (gB.perm (gA.perm i)) <;> cases gB.flip (gA.perm i) <;> cases gA.flip i <;> rfl

lemma AutQ.comap_comp {d : ℕ} (gA gB : AutQ d) (K : SimpleGraph (QVert d)) :
    (gA.comp gB).comap K = gB.comap (gA.comap K) := by
  ext u v; simp only [AutQ.comap, AutQ.comp_apply]

private lemma q3Mask_eq_of_adj_iff {GA GB : SimpleGraph (QVert 3)} [DecidableRel GA.Adj]
    [DecidableRel GB.Adj] (h : ∀ u v, GA.Adj u v ↔ GB.Adj u v) : q3Mask GA = q3Mask GB := by
  refine eq_of_bit_eq (show q3Mask GA < 2 ^ 12 from q3Mask_lt _)
    (show q3Mask GB < 2 ^ 12 from q3Mask_lt _) fun k hk => ?_
  rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q3Edges.length from hk),
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q3Edges.length from hk)]
  by_cases hadj : GA.Adj (natToVert 3 (q3Edges.getD k (0, 0)).1) (natToVert 3 (q3Edges.getD k (0, 0)).2)
  · rw [ite_eq_left hadj, ite_eq_left ((h _ _).mp hadj)]
  · rw [ite_eq_right hadj, ite_eq_right (fun h2 => hadj ((h _ _).mpr h2))]

def aut3GenSwapFirst : AutQ 3 := ⟨Equiv.swap 0 1, fun _ => false⟩
def aut3GenSwapSecond : AutQ 3 := ⟨Equiv.swap 1 2, fun _ => false⟩
def aut3GenFlipFirst : AutQ 3 := ⟨Equiv.refl _, fun i => decide (i = 0)⟩

private lemma aut3Gen_edges_match (gi : Fin 3) (k : Fin 12) :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwapFirst | ⟨1, _⟩ => aut3GenSwapSecond | ⟨2, _⟩ => aut3GenFlipFirst
    let ep := q3GenEdgePerms.getD gi.1 []
    let e := q3Edges.getD k.1 (0, 0)
    let u := vertToNat (g.inv.apply (natToVert 3 e.1))
    let v := vertToNat (g.inv.apply (natToVert 3 e.2))
    let e' := q3Edges.getD (ep.getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases gi <;> fin_cases k <;> decide

private lemma aut3Gen_isPerm (gi : Fin 3) :
    (q3GenEdgePerms.getD gi.1 []).length = 12 ∧ ∀ k < 12, k ∈ q3GenEdgePerms.getD gi.1 [] := by
  fin_cases gi <;> decide

private lemma q3Mask_comap_gen (gi : Fin 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwapFirst | ⟨1, _⟩ => aut3GenSwapSecond | ⟨2, _⟩ => aut3GenFlipFirst
    q3Mask (g.comap K) = permMask (q3Mask K) (q3GenEdgePerms.getD gi.1 []) := by
  dsimp only
  set g := match gi with | ⟨0, _⟩ => aut3GenSwapFirst | ⟨1, _⟩ => aut3GenSwapSecond | ⟨2, _⟩ => aut3GenFlipFirst
  set ep := q3GenEdgePerms.getD gi.1 []
  have hp := aut3Gen_isPerm gi
  refine eq_of_bit_eq (show q3Mask (g.comap K) < 2 ^ 12 from q3Mask_lt _)
    (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
  have hk12 : k < 12 := hp.1 ▸ hk
  have hkd : ep.getD k 0 = j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
  rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk12⟩,
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show ep.getD k 0 < q3Edges.length from by change _ < 12; omega),
    q3Mask, bit_graphMaskOfEdges, ite_eq_left (show (⟨k, hk12⟩ : Fin 12).1 < q3Edges.length from hk12)]
  have hm := aut3Gen_edges_match gi ⟨k, hk12⟩
  dsimp only at hm
  set e := q3Edges.getD k (0, 0)
  set e' := q3Edges.getD (ep.getD k 0) (0, 0)
  have hiff : K.Adj (g.apply (natToVert 3 e'.1)) (g.apply (natToVert 3 e'.2)) ↔
      K.Adj (natToVert 3 e.1) (natToVert 3 e.2) := by
    have hu : natToVert 3 (vertToNat (g.inv.apply (natToVert 3 e.1))) = g.inv.apply (natToVert 3 e.1) :=
      natToVert_vertToNat _
    have hv : natToVert 3 (vertToNat (g.inv.apply (natToVert 3 e.2))) = g.inv.apply (natToVert 3 e.2) :=
      natToVert_vertToNat _
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hu, hv, g.apply_apply_inv, g.apply_apply_inv]
    · rw [← h1, ← h2, hu, hv, g.apply_apply_inv, g.apply_apply_inv]
      exact ⟨K.adj_symm, K.adj_symm⟩
  change (if K.Adj (g.apply (natToVert 3 e'.1)) (g.apply (natToVert 3 e'.2)) then 1 else 0) =
    if K.Adj (natToVert 3 e.1) (natToVert 3 e.2) then 1 else 0
  by_cases hadj : K.Adj (natToVert 3 e.1) (natToVert 3 e.2)
  · rw [ite_eq_left (hiff.mpr hadj), ite_eq_left hadj]
  · rw [ite_eq_right (fun h => hadj (hiff.mp h)), ite_eq_right hadj]

private lemma q3Ub_gen_inv (gi : Fin 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj]
    (hcl : isCleanQ3 (q3Mask K) = true) :
    let g := match gi with | ⟨0, _⟩ => aut3GenSwapFirst | ⟨1, _⟩ => aut3GenSwapSecond | ⟨2, _⟩ => aut3GenFlipFirst
    isCleanQ3 (q3Mask (g.comap K)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := by
  dsimp only
  set g := match gi with | ⟨0, _⟩ => aut3GenSwapFirst | ⟨1, _⟩ => aut3GenSwapSecond | ⟨2, _⟩ => aut3GenFlipFirst
  have hidx := q3Idx_spec (q3Mask_lt K)
  simp only [hcl, ↓reduceIte] at hidx
  have hmem : q3Mask K ∈ cleanQ3Masks := by
    have hc : getQ3Idx q3IdxTbl (q3Mask K) < cleanQ3Masks.length := cleanQ3Masks_length ▸ hidx.1
    rw [← hidx.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    exact List.getElem_mem hc
  have hgen := cert_q3UbGenInv
  unfold checkQ3UbGenInv at hgen
  have h1 := List.all_eq_true.mp hgen (q3Mask K) hmem
  have hgi_mem : q3GenEdgePerms.getD gi.1 [] ∈ q3GenEdgePerms := by
    have hgl : gi.1 < q3GenEdgePerms.length := gi.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
    exact List.getElem_mem hgl
  have h2 := List.all_eq_true.mp h1 _ hgi_mem
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h2
  rw [← q3Mask_comap_gen gi K] at h2
  have h2g : getQ3Idx q3IdxTbl (q3Mask (g.comap K)) < CLEAN_Q3_COUNT ∧
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := h2
  have hidx' := q3Idx_spec (q3Mask_lt (g.comap K))
  have hcl' : isCleanQ3 (q3Mask (g.comap K)) = true := by
    by_contra hnot
    have hf : isCleanQ3 (q3Mask (g.comap K)) = false := Bool.eq_false_iff.mpr hnot
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hidx'
    omega
  exact ⟨hcl', h2g.2⟩

private def Q3UbInv (a : AutQ 3) : Prop :=
  ∀ (G : SimpleGraph (QVert 3)) [DecidableRel G.Adj],
    isCleanQ3 (q3Mask G) = true →
    isCleanQ3 (q3Mask (a.comap G)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (a.comap G))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask G))

theorem q3Ub_autQ3_inv (g : AutQ 3) (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj]
    (hcl : isCleanQ3 (q3Mask K) = true) :
    isCleanQ3 (q3Mask (g.comap K)) = true ∧
    getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask (g.comap K))) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (q3Mask K)) := by
  have hcomp : ∀ {a b : AutQ 3}, Q3UbInv a → Q3UbInv b → Q3UbInv (a.comp b) := by
    intro a b ha hb G _ hG
    have h1 := ha G hG
    have h2 := hb (a.comap G) h1.1
    have hm : q3Mask ((a.comp b).comap G) = q3Mask (b.comap (a.comap G)) :=
      q3Mask_eq_of_adj_iff fun u v => by simp only [AutQ.comap, AutQ.comp_apply]
    rw [hm]
    exact ⟨h2.1, h2.2.trans h1.2⟩
  have hid : Q3UbInv ⟨Equiv.refl _, fun _ => false⟩ := by
    intro G _ hG
    have hm : q3Mask ((⟨Equiv.refl _, fun _ => false⟩ : AutQ 3).comap G) = q3Mask G :=
      q3Mask_eq_of_adj_iff fun u v => by
        have h1 : ∀ x : QVert 3, (⟨Equiv.refl _, fun _ => false⟩ : AutQ 3).apply x = x := by
          intro x; ext i; simp [AutQ.apply]
        simp only [AutQ.comap, h1]
    rw [hm]; exact ⟨hG, rfl⟩
  have hSFirst : Q3UbInv aut3GenSwapFirst := fun G _ hG => q3Ub_gen_inv 0 G hG
  have hSSecond : Q3UbInv aut3GenSwapSecond := fun G _ hG => q3Ub_gen_inv 1 G hG
  have hFFirst : Q3UbInv aut3GenFlipFirst := fun G _ hG => q3Ub_gen_inv 2 G hG
  have hFSecond : Q3UbInv ⟨Equiv.refl _, fun i => decide (i = 1)⟩ := by
    have heq : (⟨Equiv.refl _, fun i => decide (i = 1)⟩ : AutQ 3) =
        (aut3GenSwapFirst.comp aut3GenFlipFirst).comp aut3GenSwapFirst := by
      ext i <;> fin_cases i <;> decide
    rw [heq]; exact hcomp (hcomp hSFirst hFFirst) hSFirst
  have hFThird : Q3UbInv ⟨Equiv.refl _, fun i => decide (i = 2)⟩ := by
    have heq : (⟨Equiv.refl _, fun i => decide (i = 2)⟩ : AutQ 3) =
        (aut3GenSwapSecond.comp ⟨Equiv.refl _, fun i => decide (i = 1)⟩).comp aut3GenSwapSecond := by
      ext i <;> fin_cases i <;> decide
    rw [heq]; exact hcomp (hcomp hSSecond hFSecond) hSSecond
  have hfl : ∀ fl : QVert 3, Q3UbInv ⟨Equiv.refl _, fl⟩ := by
    intro fl
    let aFirst : AutQ 3 := if fl 0 then aut3GenFlipFirst else ⟨Equiv.refl _, fun _ => false⟩
    let aSecond : AutQ 3 := if fl 1 then ⟨Equiv.refl _, fun i => decide (i = 1)⟩ else ⟨Equiv.refl _, fun _ => false⟩
    let aThird : AutQ 3 := if fl 2 then ⟨Equiv.refl _, fun i => decide (i = 2)⟩ else ⟨Equiv.refl _, fun _ => false⟩
    have haFirst : Q3UbInv aFirst := by
      cases h0 : fl 0
      · simpa [aFirst, h0] using hid
      · simpa [aFirst, h0] using hFFirst
    have haSecond : Q3UbInv aSecond := by
      cases h1 : fl 1
      · simpa [aSecond, h1] using hid
      · simpa [aSecond, h1] using hFSecond
    have haThird : Q3UbInv aThird := by
      cases h2 : fl 2
      · simpa [aThird, h2] using hid
      · simpa [aThird, h2] using hFThird
    have heq : (⟨Equiv.refl _, fl⟩ : AutQ 3) = (aFirst.comp aSecond).comp aThird := by
      ext i
      · cases h0 : fl 0 <;> cases h1 : fl 1 <;> cases h2 : fl 2 <;>
          simp [aFirst, aSecond, aThird, h0, h1, h2, AutQ.comp, aut3GenFlipFirst]
      · fin_cases i <;> cases h0 : fl 0 <;> cases h1 : fl 1 <;> cases h2 : fl 2 <;>
          simp [aFirst, aSecond, aThird, h0, h1, h2, AutQ.comp, aut3GenFlipFirst]
    rw [heq]; exact hcomp (hcomp haFirst haSecond) haThird
  have hperm : ∀ π : Equiv.Perm (Fin 3), Q3UbInv ⟨π, fun _ => false⟩ := by
    intro π
    have hmem : π = Equiv.refl _ ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
        π = (Equiv.swap 1 2).trans (Equiv.swap 0 1) ∨
        π = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
        π = ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1) := by
      have hfin : ∀ σ : Equiv.Perm (Fin 3),
          σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
          σ = (Equiv.swap 1 2).trans (Equiv.swap 0 1) ∨
          σ = (Equiv.swap 0 1).trans (Equiv.swap 1 2) ∨
          σ = ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1) := by decide
      exact hfin π
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hid
    · exact hSFirst
    · exact hSSecond
    · have heq : (⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), fun _ => false⟩ : AutQ 3) =
          aut3GenSwapSecond.comp aut3GenSwapFirst := by ext i <;> simp [AutQ.comp, aut3GenSwapFirst, aut3GenSwapSecond]
      rw [heq]; exact hcomp hSSecond hSFirst
    · have heq : (⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), fun _ => false⟩ : AutQ 3) =
          aut3GenSwapFirst.comp aut3GenSwapSecond := by ext i <;> simp [AutQ.comp, aut3GenSwapFirst, aut3GenSwapSecond]
      rw [heq]; exact hcomp hSFirst hSSecond
    · have heq : (⟨((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1), fun _ => false⟩ : AutQ 3) =
          aut3GenSwapFirst.comp (aut3GenSwapSecond.comp aut3GenSwapFirst) := by
        ext i <;> simp [AutQ.comp, aut3GenSwapFirst, aut3GenSwapSecond, Equiv.trans_assoc]
      rw [heq]; exact hcomp hSFirst (hcomp hSSecond hSFirst)
  have hg_decomp : g = (⟨Equiv.refl _, g.flip⟩ : AutQ 3).comp ⟨g.perm, fun _ => false⟩ := by
    ext i <;> simp [AutQ.comp]
  have hP : Q3UbInv g := by rw [hg_decomp]; exact hcomp (hfl g.flip) (hperm g.perm)
  exact hP K hcl

/-! ## Explicit `AutQ 3` Table Embedding into `AutQ 4` and Facet Relocation -/

def perms3 : List (Equiv.Perm (Fin 3)) :=
  [Equiv.refl _,
   Equiv.swap 1 2,
   Equiv.swap 0 1,
   (Equiv.swap 1 2).trans (Equiv.swap 0 1),
   (Equiv.swap 0 1).trans (Equiv.swap 1 2),
   ((Equiv.swap 0 1).trans (Equiv.swap 1 2)).trans (Equiv.swap 0 1)]

def aut3OfIdx (idx : Fin 48) : AutQ 3 where
  perm := perms3.getD (idx.1 % 6) (Equiv.refl _)
  flip := natToVert 3 (idx.1 / 6)

private lemma aut3OfIdx_vert_match (idx : Fin 48) (v : Fin 8) :
    vertToNat ((aut3OfIdx idx).apply (natToVert 3 v.1)) =
      (q3AutVertPerms.getD idx.1 []).getD v.1 0 := by
  revert idx v; decide

private lemma aut3OfIdx_edge_match (idx : Fin 48) (k : Fin 12) :
    let e := q3Edges.getD k.1 (0, 0)
    let u := vertToNat ((aut3OfIdx idx).apply (natToVert 3 e.1))
    let v := vertToNat ((aut3OfIdx idx).apply (natToVert 3 e.2))
    let e' := q3Edges.getD ((q3AutEdgePerms.getD idx.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  revert idx k; decide

private lemma q3AutEdgePerms_isPerm (idx : Fin 48) :
    (q3AutEdgePerms.getD idx.1 []).length = 12 ∧ ∀ k < 12, k ∈ q3AutEdgePerms.getD idx.1 [] := by
  revert idx; decide

private lemma q3AutVertPerms_isPerm (idx : Fin 48) :
    (q3AutVertPerms.getD idx.1 []).length = 8 ∧ ∀ k < 8, k ∈ q3AutVertPerms.getD idx.1 [] := by
  revert idx; decide

def AutQ3.toAutQ4 (σ : AutQ 3) : AutQ 4 where
  perm :=
    { toFun := fun i => if h : i.1 < 3 then ⟨(σ.perm ⟨i.1, h⟩).1, by omega⟩ else ⟨3, by decide⟩
      invFun := fun i => if h : i.1 < 3 then ⟨(σ.perm.symm ⟨i.1, h⟩).1, by omega⟩ else ⟨3, by decide⟩
      left_inv := fun i => by
        dsimp only; by_cases h : i.1 < 3
        · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
        · simp only [h, ↓reduceDIte]
          have h3 : ¬ ((⟨3, by decide⟩ : Fin 4).1 < 3) := by decide
          rw [dite_eq_right h3]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun i => by
        dsimp only; by_cases h : i.1 < 3
        · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
        · simp only [h, ↓reduceDIte]
          have h3 : ¬ ((⟨3, by decide⟩ : Fin 4).1 < 3) := by decide
          rw [dite_eq_right h3]; exact Fin.ext (by dsimp only; omega) }
  flip := fun i => if h : i.1 < 3 then σ.flip ⟨i.1, h⟩ else false

lemma aut3OfIdx_lo_and_pillar (idx : Fin 48) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    let g := (AutQ3.toAutQ4 (aut3OfIdx idx).inv)
    facetMask (q4Mask (g.comap K)) 6 = permMask (facetMask (q4Mask K) 6) (q3AutEdgePerms.getD idx.1 []) ∧
    pillarMask (q4Mask (g.comap K)) = permMask (pillarMask (q4Mask K)) (q3AutVertPerms.getD idx.1 []) := by
  dsimp only
  set σ := aut3OfIdx idx
  set g := AutQ3.toAutQ4 σ.inv
  have hto4_vert : ∀ (x : QVert 3) (b : Bool),
      g.apply (fun j : Fin 4 => if h : j.1 < 3 then x ⟨j.1, h⟩ else b) =
        fun j : Fin 4 => if h : j.1 < 3 then σ.inv.apply x ⟨j.1, h⟩ else b := by
    intro x b; ext j; dsimp only [g, AutQ3.toAutQ4, AutQ.apply, Equiv.coe_fn_mk]
    by_cases h : j.1 < 3
    · simp only [h, ↓reduceDIte, Fin.is_lt]
    · simp only [h, ↓reduceDIte, Bool.xor_false]
      rw [dite_eq_right (by decide)]
  have hfacLo_vert : ∀ x : QVert 3,
      (facetSubcube 6).vertex x = fun j : Fin 4 => if h : j.1 < 3 then x ⟨j.1, h⟩ else false := by
    intro x; ext j
    by_cases h : j.1 < 3
    · rw [dite_eq_left h]
      have hd : (facetSubcube 6).dirs ⟨j.1, h⟩ = j := by
        apply Fin.ext
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ ⟨j.1, h⟩).1 = j.1
        rw [rem3Of4_val]; dsimp only; split_ifs <;> omega
      conv_lhs => rw [← hd]
      rw [(facetSubcube 6).vertex_dirs]
    · rw [dite_eq_right h]
      rw [(facetSubcube 6).vertex_other x (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ i).1 = j.1 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
      simp [facetSubcube]
  constructor
  · have hp := q3AutEdgePerms_isPerm idx
    rw [facetMask_q4Mask_eq, facetMask_q4Mask_eq]
    refine eq_of_bit_eq (show q3Mask _ < 2 ^ 12 from q3Mask_lt _)
      (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
    have hk12 : k < 12 := hp.1 ▸ hk
    have hkd : (q3AutEdgePerms.getD idx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk12⟩,
      q3Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q3AutEdgePerms.getD idx.1 []).getD k 0 < q3Edges.length from by change _ < 12; omega),
      q3Mask, bit_graphMaskOfEdges, ite_eq_left (show (⟨k, hk12⟩ : Fin 12).1 < q3Edges.length from hk12)]
    have hm := aut3OfIdx_edge_match idx ⟨k, hk12⟩
    dsimp only at hm
    set e := q3Edges.getD k (0, 0)
    set e' := q3Edges.getD ((q3AutEdgePerms.getD idx.1 []).getD k 0) (0, 0)
    change (if K.Adj (g.apply ((facetSubcube 6).vertex (natToVert 3 e'.1)))
                     (g.apply ((facetSubcube 6).vertex (natToVert 3 e'.2))) then 1 else 0) =
      if K.Adj ((facetSubcube 6).vertex (natToVert 3 e.1))
               ((facetSubcube 6).vertex (natToVert 3 e.2)) then 1 else 0
    simp only [hfacLo_vert, hto4_vert]
    have hu := natToVert_vertToNat (σ.apply (natToVert 3 e.1))
    have hv := natToVert_vertToNat (σ.apply (natToVert 3 e.2))
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hu, hv, σ.apply_inv_apply, σ.apply_inv_apply]
    · rw [← h1, ← h2, hu, hv, σ.apply_inv_apply, σ.apply_inv_apply]
      exact ite_adj_symm K _ _
  · have hp := q3AutVertPerms_isPerm idx
    refine eq_of_bit_eq (show pillarMask _ < 2 ^ 8 from pillarMask_lt _)
      (permMask_perm_spec hp.1 hp.2 _).1 fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp.2 j hj)
    have hk8 : k < 8 := hp.1 ▸ hk
    have hkd : (q3AutVertPerms.getD idx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd, (permMask_perm_spec hp.1 hp.2 _).2 ⟨k, hk8⟩]
    have hpil_bit : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj] (v : Fin 8),
        bit (pillarMask (q4Mask G)) v.1 =
          if G.Adj (fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else false)
                   (fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else true)
          then 1 else 0 := by
      intro G _ v
      unfold pillarMask
      rw [bit_extractMask, ite_eq_left (show v.1 < ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).length from v.2),
        q4Mask, bit_graphMaskOfEdges]
      have hv24 : ([24, 25, 26, 27, 28, 29, 30, 31].getD v.1 0) = 24 + v.1 := by fin_cases v <;> decide
      rw [hv24, ite_eq_left (show 24 + v.1 < q4Edges.length from by change _ < 32; omega)]
      have heF : natToVert 4 (q4Edges.getD (24 + v.1) (0, 0)).1 =
          fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else false := by
        fin_cases v <;> decide
      have heS : natToVert 4 (q4Edges.getD (24 + v.1) (0, 0)).2 =
          fun i : Fin 4 => if h : i.1 < 3 then natToVert 3 v.1 ⟨i.1, h⟩ else true := by
        fin_cases v <;> decide
      rw [heF, heS]
    rw [hpil_bit (g.comap K) ⟨_, by omega⟩, hpil_bit K ⟨k, hk8⟩]
    change (if K.Adj (g.apply _) (g.apply _) then 1 else 0) = _
    rw [hto4_vert, hto4_vert]
    dsimp only
    have hm : (q3AutVertPerms.getD idx.1 []).getD k 0 = vertToNat (σ.apply (natToVert 3 k)) :=
      (aut3OfIdx_vert_match idx ⟨k, hk8⟩).symm
    simp only [hm, natToVert_vertToNat, σ.apply_inv_apply]

private lemma mod2_two_mul_add_ite (n : ℕ) (x : Bool) :
    decide ((2 * n + if x then 1 else 0) % 2 = 1) = x := by
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
  · simp only [↓reduceIte, decide_eq_true_eq]; omega

lemma autQ4_facet_pullback (g : AutQ 4) (f : Fin 8) :
    ∃ (f' : Fin 8) (σ : AutQ 3),
      ∀ x : QVert 3, g.apply ((facetSubcube f).vertex x) = (facetSubcube f').vertex (σ.apply x) := by
  set df : Fin 4 := ⟨f.1 / 2, by omega⟩
  set b : Bool := decide (f.1 % 2 = 1)
  set df' : Fin 4 := g.perm.symm df
  set b' : Bool := xor b (g.flip df')
  let f' : Fin 8 := ⟨2 * df'.1 + (if b' then 1 else 0), by
    cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩
  have hdir_ne : ∀ i : Fin 3, g.perm.symm ((facetSubcube f).dirs i) ≠ df' := fun i h => by
    have h1 := congrArg Fin.val (g.perm.symm.injective h)
    change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at h1
    rw [rem3Of4_val] at h1; dsimp only at h1; split_ifs at h1 <;> omega
  have hmem_range : ∀ j : Fin 4, j ≠ df' → ∃ i : Fin 3, (facetSubcube f').dirs i = j := by
    intro j hj
    have hdiv : f'.1 / 2 = df'.1 := by
      dsimp only [f']; cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    by_cases hlt : j.1 < df'.1
    · refine ⟨⟨j.1, by omega⟩, Fin.ext ?_⟩
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨j.1, by omega⟩).1 = j.1
      rw [rem3Of4_val]; dsimp only; split_ifs <;> omega
    · refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext ?_⟩
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨j.1 - 1, by omega⟩).1 = j.1
      rw [rem3Of4_val]; dsimp only
      have : j.1 ≠ df'.1 := fun h => hj (Fin.ext h)
      split_ifs <;> omega
  let toDir : Fin 3 → Fin 3 := fun i =>
    Classical.choose (hmem_range (g.perm.symm ((facetSubcube f).dirs i)) (hdir_ne i))
  have htoDir_spec : ∀ i : Fin 3, (facetSubcube f').dirs (toDir i) = g.perm.symm ((facetSubcube f).dirs i) :=
    fun i => Classical.choose_spec (hmem_range _ (hdir_ne i))
  have htoDir_inj : Function.Injective toDir := by
    intro a c hab
    have h1 := congrArg (facetSubcube f').dirs hab
    rw [htoDir_spec, htoDir_spec] at h1
    exact (facetSubcube f).dirs.injective (g.perm.symm.injective h1)
  let eDir : Equiv.Perm (Fin 3) := Equiv.ofBijective toDir (Finite.injective_iff_bijective.mp htoDir_inj)
  let π : Equiv.Perm (Fin 3) := eDir.symm
  let σ : AutQ 3 := ⟨π, fun k => g.flip ((facetSubcube f').dirs k)⟩
  refine ⟨f', σ, fun x => ?_⟩
  ext j
  by_cases hj : j = df'
  · subst hj
    have hdiv : f'.1 / 2 = df'.1 := by
      dsimp only [f']; cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    have hmod : decide (f'.1 % 2 = 1) = b' := mod2_two_mul_add_ite df'.1 b'
    rw [(facetSubcube f').vertex_other _ (by
      intro i hi; have hv := congrArg Fin.val hi
      change (rem3Of4 ⟨f'.1 / 2, by omega⟩ i).1 = df'.1 at hv
      rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
    simp only [AutQ.apply, df', Equiv.apply_symm_apply]
    rw [(facetSubcube f).vertex_other x (by
      intro i hi; have hv := congrArg Fin.val hi
      change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at hv
      rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
    simp only [facetSubcube, hdiv]
    have hL : decide (df.1 = f.1 / 2 ∧ f.1 % 2 = 1) = b := by
      change decide (f.1 / 2 = f.1 / 2 ∧ f.1 % 2 = 1) = decide (f.1 % 2 = 1); simp
    have hR : decide ((g.perm.symm df).1 = df'.1 ∧ f'.1 % 2 = 1) = b' := by
      change decide (df'.1 = df'.1 ∧ f'.1 % 2 = 1) = b'; simpa using hmod
    rw [hL, hR]
  · obtain ⟨k, rfl⟩ := hmem_range j hj
    rw [(facetSubcube f').vertex_dirs]
    have hto : (facetSubcube f').dirs k = g.perm.symm ((facetSubcube f).dirs (π k)) := by
      have h1 := htoDir_spec (π k)
      have h2 : toDir (π k) = k := eDir.apply_symm_apply k
      rwa [h2] at h1
    simp only [AutQ.apply, σ]
    have hg : g.perm ((facetSubcube f').dirs k) = (facetSubcube f).dirs (π k) := by
      rw [hto, Equiv.apply_symm_apply]
    rw [hg, (facetSubcube f).vertex_dirs]

lemma autQ4_preserves_clean_facets (g : AutQ 4) {K : SimpleGraph (QVert 4)}
    (hP5 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K)) :
    ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback (g.comap K)) := by
  intro f hf
  obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g f
  have heq : (facetSubcube f).pullback (g.comap K) = σ.comap ((facetSubcube f').pullback K) := by
    ext x y; simp only [OrientedSubcube.pullback, AutQ.comap, hspec]
  rw [heq, σ.comap_hasP5InQ3_iff] at hf
  exact hP5 f' hf

def moveFacetToLo (fStar : Fin 8) : AutQ 4 where
  perm := Equiv.swap ⟨fStar.1 / 2, by omega⟩ 3
  flip := fun i => decide (i = ⟨fStar.1 / 2, by omega⟩ ∧ fStar.1 % 2 = 1)

lemma moveFacetToLo_maps_lo (fStar : Fin 8) :
    ∃ σ : AutQ 3, ∀ x : QVert 3,
      (moveFacetToLo fStar).apply ((facetSubcube 6).vertex x) = (facetSubcube fStar).vertex (σ.apply x) := by
  obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback (moveFacetToLo fStar) 6
  have hf'_eq : f' = fStar := by
    have hval : ∀ x : QVert 3,
        (moveFacetToLo fStar).apply ((facetSubcube 6).vertex x) ⟨fStar.1 / 2, by omega⟩ =
          decide (fStar.1 % 2 = 1) := by
      intro x
      dsimp only [moveFacetToLo, AutQ.apply]
      rw [Equiv.swap_apply_left]
      rw [(facetSubcube 6).vertex_other x (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ i).1 = 3 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
      simp [facetSubcube]
    have hconst : ∀ y : QVert 3,
        (facetSubcube f').vertex y ⟨fStar.1 / 2, by omega⟩ = decide (fStar.1 % 2 = 1) := by
      intro y
      have h1 := congrFun (hspec (σ.inv.apply y)) ⟨fStar.1 / 2, by omega⟩
      rw [σ.apply_apply_inv, hval] at h1
      exact h1.symm
    have hdiv : f'.1 / 2 = fStar.1 / 2 := by
      by_contra hne
      have hmem : ∃ i : Fin 3, (facetSubcube f').dirs i = ⟨fStar.1 / 2, by omega⟩ := by
        by_cases hlt : fStar.1 / 2 < f'.1 / 2
        · refine ⟨⟨fStar.1 / 2, by omega⟩, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨fStar.1 / 2, by omega⟩).1 = fStar.1 / 2
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
        · refine ⟨⟨fStar.1 / 2 - 1, by omega⟩, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ ⟨fStar.1 / 2 - 1, by omega⟩).1 = fStar.1 / 2
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
      rcases hmem with ⟨i, hi⟩
      have hF := hconst (fun _ => false)
      have hT := hconst (fun _ => true)
      rw [← hi, (facetSubcube f').vertex_dirs] at hF hT
      cases hF.trans hT.symm
    have hmod : f'.1 % 2 = fStar.1 % 2 := by
      have hF := hconst (fun _ => false)
      rw [(facetSubcube f').vertex_other _ (by
        intro i hi; have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨f'.1 / 2, by omega⟩ i).1 = fStar.1 / 2 at hv
        rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)] at hF
      simp only [facetSubcube, hdiv] at hF
      by_cases h1 : f'.1 % 2 = 1 <;> by_cases h2 : fStar.1 % 2 = 1 <;> simp_all
    exact Fin.ext (by omega)
  subst hf'_eq
  exact ⟨σ, hspec⟩

/-! ## Clean-`Q₃` and `B₅`-Free Witness Extraction -/

private lemma c6Cycle_vert_lt_and_inj (ci : Fin 16) (start : Fin 6) :
    (∀ r : Fin 6, (q3C6VertCycles.getD ci.1 []).getD ((start.1 + r.1) % 6) 0 < 8) ∧
    ∀ (a b : Fin 6), a ≠ b →
      (q3C6VertCycles.getD ci.1 []).getD ((start.1 + a.1) % 6) 0 ≠
        (q3C6VertCycles.getD ci.1 []).getD ((start.1 + b.1) % 6) 0 := by
  revert ci start; decide

private lemma c6Cycle_step_edge (ci : Fin 16) (start : Fin 6) (r : Fin 5) :
    let vs := q3C6VertCycles.getD ci.1 []
    let es := q3C6EdgeLists.getD ci.1 []
    let u := vs.getD ((start.1 + r.1) % 6) 0
    let v := vs.getD ((start.1 + r.1 + 1) % 6) 0
    let ei := es.getD ((start.1 + r.1) % 6) 0
    ei < 12 ∧ ((u = (q3Edges.getD ei (0, 0)).1 ∧ v = (q3Edges.getD ei (0, 0)).2) ∨
              (u = (q3Edges.getD ei (0, 0)).2 ∧ v = (q3Edges.getD ei (0, 0)).1)) := by
  revert ci start r; decide

private lemma c6Cycle_end_flip (ci : Fin 16) (start : Fin 6) :
    ∃ aAxis : Fin 3,
      natToVert 3 ((q3C6VertCycles.getD ci.1 []).getD ((start.1 + 5) % 6) 0) =
        flipCoord (natToVert 3 ((q3C6VertCycles.getD ci.1 []).getD (start.1 % 6) 0)) aAxis := by
  revert ci start; decide

private lemma c6EdgeList_expand (ci : Fin 16) (m : ℕ) :
    let es := q3C6EdgeLists.getD ci.1 []
    popcountList m es =
      bit m (es.getD 0 0) + (bit m (es.getD 1 0) + (bit m (es.getD 2 0) +
        (bit m (es.getD 3 0) + (bit m (es.getD 4 0) + bit m (es.getD 5 0))))) := by
  fin_cases ci <;> rfl

private lemma allC6AtMostFour_false_exists :
    ∀ (m : ℕ) (cs : List (List ℕ)),
      allC6AtMostFour m cs = false → ∃ c ∈ cs, 5 ≤ popcountList m c
  | _, [], h => by cases h
  | m, c :: rest, h => by
    unfold allC6AtMostFour at h
    by_cases hle : popcountList m c ≤ 4
    · have hb : Nat.ble (popcountList m c) 4 = true := Nat.ble_eq.mpr hle
      rw [hb, ite_eq_left rfl] at h
      obtain ⟨c', hmem, h5⟩ := allC6AtMostFour_false_exists m rest h
      exact ⟨c', List.mem_cons_of_mem _ hmem, h5⟩
    · exact ⟨c, List.mem_cons_self, by omega⟩

lemma isCleanQ3_of_not_hasP5InQ3 {K3 : SimpleGraph (QVert 3)} [DecidableRel K3.Adj]
    (hnot : ¬ HasP5InQ3 K3) : isCleanQ3 (q3Mask K3) = true := by
  by_contra hne
  have hfalse : allC6AtMostFour (q3Mask K3) q3C6EdgeLists = false := Bool.eq_false_iff.mpr hne
  obtain ⟨c, hc_mem, h5⟩ := allC6AtMostFour_false_exists (q3Mask K3) q3C6EdgeLists hfalse
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hc_mem
  have hlen16 : q3C6EdgeLists.length = 16 := rfl
  let ci : Fin 16 := ⟨idx, hlen16 ▸ hidx_lt⟩
  have hc_eq : q3C6EdgeLists.getD ci.1 [] = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; exact hget
  rw [← hc_eq, c6EdgeList_expand ci (q3Mask K3)] at h5
  set es := q3C6EdgeLists.getD ci.1 []
  have hb_le : ∀ k : ℕ, bit (q3Mask K3) (es.getD k 0) ≤ 1 := fun k => bit_le_one _ _
  have hbFF := hb_le 0; have hbFT := hb_le 1; have hbTF := hb_le 2
  have hbTT := hb_le 3; have hbFour := hb_le 4; have hbFive := hb_le 5
  have h5_explicit : 5 ≤ bit (q3Mask K3) (es.getD 0 0) + (bit (q3Mask K3) (es.getD 1 0) +
      (bit (q3Mask K3) (es.getD 2 0) + (bit (q3Mask K3) (es.getD 3 0) +
      (bit (q3Mask K3) (es.getD 4 0) + bit (q3Mask K3) (es.getD 5 0))))) := h5
  have h6bits : ∀ (b0 b1 b2 b3 b4 b5 : ℕ),
      b0 ≤ 1 → b1 ≤ 1 → b2 ≤ 1 → b3 ≤ 1 → b4 ≤ 1 → b5 ≤ 1 →
      5 ≤ b0 + (b1 + (b2 + (b3 + (b4 + b5)))) →
      (b0 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1) ∨
      (b1 = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1) ∨
      (b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b0 = 1) ∨
      (b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b0 = 1 ∧ b1 = 1) ∨
      (b4 = 1 ∧ b5 = 1 ∧ b0 = 1 ∧ b1 = 1 ∧ b2 = 1) ∨
      (b5 = 1 ∧ b0 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 1) := by
    omega
  have hex_start : ∃ start : Fin 6, ∀ r : Fin 5,
      bit (q3Mask K3) (es.getD ((start.1 + r.1) % 6) 0) = 1 := by
    rcases h6bits _ _ _ _ _ _ hbFF hbFT hbTF hbTT hbFour hbFive h5_explicit with
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5'⟩ | ⟨h2, h3, h4, h5', h0⟩ |
      ⟨h3, h4, h5', h0, h1⟩ | ⟨h4, h5', h0, h1, h2⟩ | ⟨h5', h0, h1, h2, h3⟩
    · refine ⟨0, fun r => ?_⟩; fin_cases r <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
    · refine ⟨1, fun r => ?_⟩; fin_cases r <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5'
    · refine ⟨2, fun r => ?_⟩; fin_cases r <;> first | exact h2 | exact h3 | exact h4 | exact h5' | exact h0
    · refine ⟨3, fun r => ?_⟩; fin_cases r <;> first | exact h3 | exact h4 | exact h5' | exact h0 | exact h1
    · refine ⟨4, fun r => ?_⟩; fin_cases r <;> first | exact h4 | exact h5' | exact h0 | exact h1 | exact h2
    · refine ⟨5, fun r => ?_⟩; fin_cases r <;> first | exact h5' | exact h0 | exact h1 | exact h2 | exact h3
  rcases hex_start with ⟨start, hbits⟩
  have hvi := c6Cycle_vert_lt_and_inj ci start
  let fFun : Fin 6 → QVert 3 :=
    fun r => natToVert 3 ((q3C6VertCycles.getD ci.1 []).getD ((start.1 + r.1) % 6) 0)
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    by_contra hne_ab
    exact hvi.2 a b hne_ab (natToVert_inj (hvi.1 a) (hvi.1 b) hab)
  obtain ⟨aAxis, hend⟩ := c6Cycle_end_flip ci start
  have hstep_adj : ∀ r : Fin 5,
      K3.Adj (fFun ⟨r.1, by omega⟩) (fFun ⟨r.1 + 1, by omega⟩) := by
    intro r
    have hst := c6Cycle_step_edge ci start r
    dsimp only at hst
    have hb1 := hbits r
    rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left (show es.getD ((start.1 + r.1) % 6) 0 < q3Edges.length from hst.1)] at hb1
    have hadj_e : K3.Adj
        (natToVert 3 (q3Edges.getD (es.getD ((start.1 + r.1) % 6) 0) (0, 0)).1)
        (natToVert 3 (q3Edges.getD (es.getD ((start.1 + r.1) % 6) 0) (0, 0)).2) := by
      by_contra hna; rw [ite_eq_right hna] at hb1; omega
    dsimp only [fFun]
    have hadd_assoc : start.1 + (r.1 + 1) = start.1 + r.1 + 1 := by omega
    rw [hadd_assoc]
    rcases hst.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]; exact hadj_e
    · rw [hu, hv]; exact K3.adj_symm hadj_e
  apply hnot
  refine ⟨⟨fFun, hf_inj⟩, aAxis, ?_, hstep_adj 0, hstep_adj 1, hstep_adj 2, hstep_adj 3, hstep_adj 4⟩
  simpa [fFun, Nat.add_zero] using hend

private def checkB5WitnessAt (idx : ℕ) : Bool :=
  let (j, d0, d1, d2, u) := q4B5Witnesses.getD idx (0, 0, 0, 0, 0)
  let es := q4B5EdgeLists.getD idx []
  let okAxes := Nat.blt j 4 && Nat.blt d0 4 && Nat.blt d1 4 && Nat.blt d2 4 &&
    !(Nat.beq d0 j) && !(Nat.beq d1 j) && !(Nat.beq d2 j) &&
    !(Nat.beq d0 d1) && !(Nat.beq d0 d2) && !(Nat.beq d1 d2)
  let okU := Nat.blt u 16 && Nat.beq es.length 5
  let uj := flipNat u j
  let w1 := flipNat uj d0
  let w2 := flipNat w1 d1
  let vj := flipNat w2 d2
  let v := flipNat vj j
  let matchStepB (x y : ℕ) : Bool :=
    (List.range 5).any fun k =>
      let ei := es.getD k 99
      let p := q4Edges.getD ei (0, 0)
      Nat.blt ei 32 && ((Nat.beq x p.1 && Nat.beq y p.2) || (Nat.beq x p.2 && Nat.beq y p.1))
  okAxes && okU && matchStepB u uj && matchStepB uj w1 && matchStepB w1 w2 && matchStepB w2 vj && matchStepB vj v

private lemma cert_b5Witnesses_all : (List.range 192).all checkB5WitnessAt = true := by decide +kernel

private lemma flipNat_eq_vertToNat_flipCoord {u : ℕ} (hu : u < 16) (d : Fin 4) :
    flipNat u d.1 = vertToNat (flipCoord (natToVert 4 u) d) := by
  revert u d; decide

private lemma b5Witness_spec (wi : Fin 192) :
    let w := q4B5Witnesses.getD wi.1 (0, 0, 0, 0, 0)
    let es := q4B5EdgeLists.getD wi.1 []
    es.length = 5 ∧
    ∃ (j dA dB dC : Fin 4),
      w.2.2.2.2 < 16 ∧
      dA ≠ j ∧ dB ≠ j ∧ dC ≠ j ∧ dA ≠ dB ∧ dA ≠ dC ∧ dB ≠ dC ∧
      let u := natToVert 4 w.2.2.2.2
      let uj := flipCoord u j
      let wA := flipCoord uj dA
      let wB := flipCoord wA dB
      let vj := flipCoord wB dC
      let v := flipCoord vj j
      let matchStep (x y : QVert 4) : Prop :=
        ∃ idx : Fin 5,
          let ei := es.getD idx.1 99
          ei < 32 ∧
          ((vertToNat x = (q4Edges.getD ei (0, 0)).1 ∧ vertToNat y = (q4Edges.getD ei (0, 0)).2) ∨
           (vertToNat x = (q4Edges.getD ei (0, 0)).2 ∧ vertToNat y = (q4Edges.getD ei (0, 0)).1))
      matchStep u uj ∧ matchStep uj wA ∧ matchStep wA wB ∧ matchStep wB vj ∧ matchStep vj v := by
  have hchk := List.all_eq_true.mp cert_b5Witnesses_all wi.1 (List.mem_range.mpr wi.2)
  unfold checkB5WitnessAt at hchk
  dsimp only at hchk ⊢
  set w := q4B5Witnesses.getD wi.1 (0, 0, 0, 0, 0)
  set es := q4B5EdgeLists.getD wi.1 []
  rcases hw : w with ⟨j, d0, d1, d2, u⟩
  rw [hw] at hchk
  dsimp only at hchk ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Nat.blt_eq, Nat.beq_eq, List.any_eq_true, List.mem_range, and_assoc] at hchk
  rcases hchk with ⟨hj4, hd04, hd14, hd24, hd0j, hd1j, hd2j,
    hd01, hd02, hd12, hu16, hlen5, ms0, ms1, ms2, ms3, ms4⟩
  refine ⟨hlen5, ⟨j, hj4⟩, ⟨d0, hd04⟩, ⟨d1, hd14⟩, ⟨d2, hd24⟩, hu16,
    fun h => hd0j (congrArg Fin.val h), fun h => hd1j (congrArg Fin.val h),
    fun h => hd2j (congrArg Fin.val h), fun h => hd01 (congrArg Fin.val h),
    fun h => hd02 (congrArg Fin.val h), fun h => hd12 (congrArg Fin.val h), ?_⟩
  have hu_eq : u = vertToNat (natToVert 4 u) := (vertToNat_natToVert hu16).symm
  have huj_lt : flipNat u j < 16 := by
    rw [flipNat_eq_vertToNat_flipCoord hu16 ⟨j, hj4⟩]; exact vertToNat_lt _
  have huj_eq : flipNat u j = vertToNat (flipCoord (natToVert 4 u) ⟨j, hj4⟩) :=
    flipNat_eq_vertToNat_flipCoord hu16 ⟨j, hj4⟩
  have hw1_lt : flipNat (flipNat u j) d0 < 16 := by
    rw [flipNat_eq_vertToNat_flipCoord huj_lt ⟨d0, hd04⟩]; exact vertToNat_lt _
  have hw1_eq : flipNat (flipNat u j) d0 =
      vertToNat (flipCoord (flipCoord (natToVert 4 u) ⟨j, hj4⟩) ⟨d0, hd04⟩) := by
    rw [flipNat_eq_vertToNat_flipCoord huj_lt ⟨d0, hd04⟩, huj_eq, natToVert_vertToNat]
  have hw2_lt : flipNat (flipNat (flipNat u j) d0) d1 < 16 := by
    rw [flipNat_eq_vertToNat_flipCoord hw1_lt ⟨d1, hd14⟩]; exact vertToNat_lt _
  have hw2_eq : flipNat (flipNat (flipNat u j) d0) d1 =
      vertToNat (flipCoord (flipCoord (flipCoord (natToVert 4 u) ⟨j, hj4⟩) ⟨d0, hd04⟩) ⟨d1, hd14⟩) := by
    rw [flipNat_eq_vertToNat_flipCoord hw1_lt ⟨d1, hd14⟩, hw1_eq, natToVert_vertToNat]
  have hvj_lt : flipNat (flipNat (flipNat (flipNat u j) d0) d1) d2 < 16 := by
    rw [flipNat_eq_vertToNat_flipCoord hw2_lt ⟨d2, hd24⟩]; exact vertToNat_lt _
  have hvj_eq : flipNat (flipNat (flipNat (flipNat u j) d0) d1) d2 =
      vertToNat (flipCoord (flipCoord (flipCoord (flipCoord (natToVert 4 u) ⟨j, hj4⟩) ⟨d0, hd04⟩) ⟨d1, hd14⟩) ⟨d2, hd24⟩) := by
    rw [flipNat_eq_vertToNat_flipCoord hw2_lt ⟨d2, hd24⟩, hw2_eq, natToVert_vertToNat]
  have hv_eq : flipNat (flipNat (flipNat (flipNat (flipNat u j) d0) d1) d2) j =
      vertToNat (flipCoord (flipCoord (flipCoord (flipCoord (flipCoord (natToVert 4 u) ⟨j, hj4⟩) ⟨d0, hd04⟩) ⟨d1, hd14⟩) ⟨d2, hd24⟩) ⟨j, hj4⟩) := by
    rw [flipNat_eq_vertToNat_flipCoord hvj_lt ⟨j, hj4⟩, hvj_eq, natToVert_vertToNat]
  rcases ms0 with ⟨k0, hk0, h0⟩; rcases ms1 with ⟨k1, hk1, h1⟩
  rcases ms2 with ⟨k2, hk2, h2⟩; rcases ms3 with ⟨k3, hk3, h3⟩
  rcases ms4 with ⟨k4, hk4, h4⟩
  rw [huj_eq, hu_eq, natToVert_vertToNat] at h0
  rw [hw1_eq, huj_eq] at h1
  rw [hw2_eq, hw1_eq] at h2
  rw [hvj_eq, hw2_eq] at h3
  rw [hv_eq, hvj_eq] at h4
  exact ⟨⟨⟨k0, hk0⟩, h0⟩, ⟨⟨k1, hk1⟩, h1⟩, ⟨⟨k2, hk2⟩, h2⟩, ⟨⟨k3, hk3⟩, h3⟩, ⟨⟨k4, hk4⟩, h4⟩⟩

private lemma findPowIdx_spec (d : ℕ) :
    ∀ (rem cur i : ℕ), findPowIdx d rem cur = some i → cur ≤ i ∧ i < cur + rem ∧ d = 2 ^ i
  | 0, _, _, h => by simp [findPowIdx] at h
  | rem + 1, cur, i, h => by
    unfold findPowIdx at h
    by_cases heq : d = 2 ^ cur
    · have hb : Nat.beq d (Nat.pow 2 cur) = true := Nat.beq_eq.mpr heq
      rw [hb, ite_eq_left rfl] at h
      cases h
      exact ⟨le_refl _, by omega, heq⟩
    · have hb : Nat.beq d (Nat.pow 2 cur) = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact heq
      rw [hb, ite_eq_right (by decide)] at h
      obtain ⟨h1, h2, h3⟩ := findPowIdx_spec d rem (cur + 1) i h
      exact ⟨by omega, by omega, h3⟩

private lemma b5Trie_bit_lo {m4 i : ℕ} (hi : i < 12)
    (hb : ((facetMask m4 6) / 2 ^ i) % 2 = 1) :
    bit m4 (loInQ4.getD i 99) = 1 := by
  have hfac : facetMask m4 6 = extractMask m4 loInQ4 := rfl
  have hbit : bit (extractMask m4 loInQ4) i = 1 := by rw [← hfac]; exact hb
  rw [bit_extractMask, ite_eq_left (show i < loInQ4.length from hi)] at hbit
  have hgd : loInQ4.getD i 99 = loInQ4.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < loInQ4.length from hi), Option.getD_some, Option.getD_some]
  rwa [hgd]

private lemma b5Trie_bit_pil {m4 i : ℕ} (hi : i < 8)
    (hb : ((pillarMask m4) / 2 ^ i) % 2 = 1) :
    bit m4 (24 + i) = 1 := by
  have hbit : bit (pillarMask m4) i = 1 := hb
  unfold pillarMask at hbit
  rw [bit_extractMask, ite_eq_left (show i < ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).length from hi)] at hbit
  have hgd : ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).getD i 0 = 24 + i := by
    interval_cases i <;> rfl
  rwa [hgd] at hbit

private lemma b5Trie_bit_hi {m4 i : ℕ} (hi : i < 12)
    (hb : ((facetMask m4 7) / 2 ^ i) % 2 = 1) :
    bit m4 (hiInQ4.getD i 99) = 1 := by
  have hfac : facetMask m4 7 = extractMask m4 hiInQ4 := rfl
  have hbit : bit (extractMask m4 hiInQ4) i = 1 := by rw [← hfac]; exact hb
  rw [bit_extractMask, ite_eq_left (show i < hiInQ4.length from hi)] at hbit
  have hgd : hiInQ4.getD i 99 = hiInQ4.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < hiInQ4.length from hi), Option.getD_some, Option.getD_some]
  rwa [hgd]

private lemma evalB5Trie_sound_go (m4 : ℕ) :
    ∀ (tr : B5Trie) (known : List ℕ),
      checkB5TrieValid known tr = true →
      (∀ e ∈ known, bit m4 e = 1) →
      evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) tr = true →
      ∃ es ∈ q4B5EdgeLists, ∀ e ∈ es, bit m4 e = 1
  | .none, _, _, _, hev => by simp [evalB5Trie] at hev
  | .found, known, hv, hk, _ => by
    simp only [checkB5TrieValid, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hv
    rcases hv with ⟨es, hes_mem, hall⟩
    exact ⟨es, hes_mem, fun e he => hk e (hall e he)⟩
  | .testLo d y n, known, hv, hk, hev => by
    unfold checkB5TrieValid at hv
    cases hf : findPowIdx d 12 0 with
    | none => rw [hf] at hv; cases hv
    | some i =>
      rw [hf] at hv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨_, hi12, rfl⟩ := findPowIdx_spec d 12 0 i hf
      unfold evalB5Trie at hev
      by_cases hbit : Nat.beq (Nat.mod (Nat.div (facetMask m4 6) (2 ^ i)) 2) 1 = true
      · rw [hbit, ite_eq_left rfl] at hev
        have hb1 : bit m4 (loInQ4.getD i 99) = 1 :=
          b5Trie_bit_lo (by omega) (Nat.beq_eq.mp hbit)
        by_cases hy : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = true
        · exact evalB5Trie_sound_go m4 y _ hv.1
            (fun e he => by rcases List.mem_cons.mp he with rfl | ht; exact hb1; exact hk e ht) hy
        · have hyf : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = false :=
            Bool.eq_false_iff.mpr hy
          rw [hyf, ite_eq_right (by decide)] at hev
          exact evalB5Trie_sound_go m4 n known hv.2 hk hev
      · have hbf : Nat.beq (Nat.mod (Nat.div (facetMask m4 6) (2 ^ i)) 2) 1 = false :=
          Bool.eq_false_iff.mpr hbit
        rw [hbf, ite_eq_right (by decide)] at hev
        exact evalB5Trie_sound_go m4 n known hv.2 hk hev
  | .testP d y n, known, hv, hk, hev => by
    unfold checkB5TrieValid at hv
    cases hf : findPowIdx d 8 0 with
    | none => rw [hf] at hv; cases hv
    | some i =>
      rw [hf] at hv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨_, hi8, rfl⟩ := findPowIdx_spec d 8 0 i hf
      unfold evalB5Trie at hev
      by_cases hbit : Nat.beq (Nat.mod (Nat.div (pillarMask m4) (2 ^ i)) 2) 1 = true
      · rw [hbit, ite_eq_left rfl] at hev
        have hb1 : bit m4 (24 + i) = 1 :=
          b5Trie_bit_pil (by omega) (Nat.beq_eq.mp hbit)
        by_cases hy : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = true
        · exact evalB5Trie_sound_go m4 y _ hv.1
            (fun e he => by rcases List.mem_cons.mp he with rfl | ht; exact hb1; exact hk e ht) hy
        · have hyf : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = false :=
            Bool.eq_false_iff.mpr hy
          rw [hyf, ite_eq_right (by decide)] at hev
          exact evalB5Trie_sound_go m4 n known hv.2 hk hev
      · have hbf : Nat.beq (Nat.mod (Nat.div (pillarMask m4) (2 ^ i)) 2) 1 = false :=
          Bool.eq_false_iff.mpr hbit
        rw [hbf, ite_eq_right (by decide)] at hev
        exact evalB5Trie_sound_go m4 n known hv.2 hk hev
  | .testHi d y n, known, hv, hk, hev => by
    unfold checkB5TrieValid at hv
    cases hf : findPowIdx d 12 0 with
    | none => rw [hf] at hv; cases hv
    | some i =>
      rw [hf] at hv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨_, hi12, rfl⟩ := findPowIdx_spec d 12 0 i hf
      unfold evalB5Trie at hev
      by_cases hbit : Nat.beq (Nat.mod (Nat.div (facetMask m4 7) (2 ^ i)) 2) 1 = true
      · rw [hbit, ite_eq_left rfl] at hev
        have hb1 : bit m4 (hiInQ4.getD i 99) = 1 :=
          b5Trie_bit_hi (by omega) (Nat.beq_eq.mp hbit)
        by_cases hy : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = true
        · exact evalB5Trie_sound_go m4 y _ hv.1
            (fun e he => by rcases List.mem_cons.mp he with rfl | ht; exact hb1; exact hk e ht) hy
        · have hyf : evalB5Trie (facetMask m4 6) (pillarMask m4) (facetMask m4 7) y = false :=
            Bool.eq_false_iff.mpr hy
          rw [hyf, ite_eq_right (by decide)] at hev
          exact evalB5Trie_sound_go m4 n known hv.2 hk hev
      · have hbf : Nat.beq (Nat.mod (Nat.div (facetMask m4 7) (2 ^ i)) 2) 1 = false :=
          Bool.eq_false_iff.mpr hbit
        rw [hbf, ite_eq_right (by decide)] at hev
        exact evalB5Trie_sound_go m4 n known hv.2 hk hev

lemma hasB5InQ4_of_evalB5Trie {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hev : evalB5Trie (facetMask (q4Mask K) 6) (pillarMask (q4Mask K)) (facetMask (q4Mask K) 7) fastB5Trie = true) :
    HasB5InQ4 K := by
  obtain ⟨es, hes_mem, hall⟩ :=
    evalB5Trie_sound_go (q4Mask K) fastB5Trie [] cert_fastB5Trie (fun _ h => by cases h) hev
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hes_mem
  have hlen192 : q4B5EdgeLists.length = 192 := rfl
  let wi : Fin 192 := ⟨idx, hlen192 ▸ hidx_lt⟩
  have hes_eq : q4B5EdgeLists.getD wi.1 [] = es := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; exact hget
  have hws := b5Witness_spec wi
  dsimp only at hws
  rcases hws with ⟨hlen5, j, dA, dB, dC, _, hdAj, hdBj, hdCj, hdAB, hdAC, hdBC,
    hsA, hsB, hsC, hsD, hsE⟩
  have hadj_of_match : ∀ {x y : QVert 4},
      (∃ k : Fin 5,
        let ei := (q4B5EdgeLists.getD wi.1 []).getD k.1 99
        ei < 32 ∧
        ((vertToNat x = (q4Edges.getD ei (0, 0)).1 ∧ vertToNat y = (q4Edges.getD ei (0, 0)).2) ∨
         (vertToNat x = (q4Edges.getD ei (0, 0)).2 ∧ vertToNat y = (q4Edges.getD ei (0, 0)).1))) →
      K.Adj x y := by
    rintro x y ⟨k, hei32, hm⟩
    set ei := (q4B5EdgeLists.getD wi.1 []).getD k.1 99
    have hk_lt : k.1 < es.length := by rw [← hes_eq, hlen5]; exact k.2
    have hei_mem : ei ∈ es := by
      have hget_ei : ei = es.getD k.1 99 := by rw [← hes_eq]
      rw [hget_ei, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      exact List.getElem_mem hk_lt
    have hb1 := hall ei hei_mem
    rw [q4Mask, bit_graphMaskOfEdges, ite_eq_left (show ei < q4Edges.length from hei32)] at hb1
    have hadj_e : K.Adj (natToVert 4 (q4Edges.getD ei (0, 0)).1) (natToVert 4 (q4Edges.getD ei (0, 0)).2) := by
      by_contra hna; rw [ite_eq_right hna] at hb1; omega
    have hx := natToVert_vertToNat x
    have hy := natToVert_vertToNat y
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hx, ← hy, h1, h2]; exact hadj_e
    · rw [← hx, ← hy, h1, h2]; exact K.adj_symm hadj_e
  exact ⟨j, dA, dB, dC, natToVert 4 (q4B5Witnesses.getD wi.1 (0, 0, 0, 0, 0)).2.2.2.2,
    hdAj, hdBj, hdCj, hdAB, hdAC, hdBC,
    hadj_of_match hsA, hadj_of_match hsB, hadj_of_match hsC, hadj_of_match hsD, hadj_of_match hsE⟩

/-! ## `FastEval` Table Equivalence and `checkFastRootSpec` Soundness -/

private lemma packedVecEq_eq {u v : HypercubeC10Turan.KroneckerSDP.PackedVec} (h : packedVecEq u v = true) :
    u = v := by
  cases u; cases v
  simp only [packedVecEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1.1, h.1.2, h.2]

private lemma maskInfoEq_eq {a b : Q3MaskInfo} (h : maskInfoEq a b = true) : a = b := by
  cases a; cases b
  simp only [maskInfoEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2,
    packedVecEq_eq h.1.1.1.1.1.2, packedVecEq_eq h.1.1.1.1.2,
    packedVecEq_eq h.1.1.1.2, packedVecEq_eq h.1.1.2,
    packedVecEq_eq h.1.2, packedVecEq_eq h.2]

private lemma checkNonzeroVecs_sound :
    ∀ (rem start : ℕ), checkNonzeroVecs rem start = true →
      ∀ g : ℕ, start ≤ g → g < start + rem →
        Nat.beq (getPolyAsc polyAscTbl g) 0 = false ∧
        Nat.beq (getPolyDesc polyDescTbl g) 0 = false
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, start, hchk, g, h1, h2 => by
    unfold checkNonzeroVecs at hchk
    by_cases hhead : (!(Nat.beq (getPolyAsc polyAscTbl start) 0) &&
        !(Nat.beq (getPolyDesc polyDescTbl start) 0)) = true
    · rw [hhead, ite_eq_left rfl] at hchk
      by_cases hg : g = start
      · subst hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhead
        exact hhead
      · exact checkNonzeroVecs_sound rem (start + 1) hchk g (by omega) (by omega)
    · have hf : (!(Nat.beq (getPolyAsc polyAscTbl start) 0) &&
          !(Nat.beq (getPolyDesc polyDescTbl start) 0)) = false := Bool.eq_false_iff.mpr hhead
      rw [hf, ite_eq_right (by decide)] at hchk
      cases hchk

private lemma kdotSignedParts_ignore_unused (pA pD1 pD2 sA pA1 pA2 pD sB : ℕ) :
    HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨pA, pD1, sA⟩ ⟨pA1, pD, sB⟩ =
      HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨pA, pD2, sA⟩ ⟨pA2, pD, sB⟩ := rfl

private lemma cond_false_ite {α : Type} (t e : α) : (if false = true then t else e) = e := rfl
private lemma cond_true_ite {α : Type} (t e : α) : (if true = true then t else e) = t := rfl

private lemma kdotDirect_eq_zero_right {ga paA pdA sbA pdZ sbZ : ℕ}
    (hga : Nat.beq ga 0 = false) (hpa : Nat.beq paA 0 = false) :
    kdotDirect ⟨paA, pdA, sbA⟩ zeroPackedVec =
      (if Nat.beq ga 0 then (0, 0) else if Nat.beq 0 0 then (0, 0) else
        HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨paA, 0, sbA⟩ ⟨0, pdZ, sbZ⟩) := by
  have hzz : Nat.beq 0 0 = true := rfl
  have hlhs : kdotDirect ⟨paA, pdA, sbA⟩ zeroPackedVec = (0, 0) := by
    change (if (Nat.beq paA 0) = true then (0, 0) else if (Nat.beq 0 0) = true then (0, 0) else _) = (0, 0)
    rw [hpa, cond_false_ite, hzz, cond_true_ite]
  have hrhs : (if (Nat.beq ga 0) = true then (0, 0) else if (Nat.beq 0 0) = true then (0, 0) else
      HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨paA, 0, sbA⟩ ⟨0, pdZ, sbZ⟩) = (0, 0) := by
    rw [hga, cond_false_ite, hzz, cond_true_ite]
  exact hlhs.trans hrhs.symm

private lemma kdotDirect_eq_of_ne_zero {ga gb paA pdA sbA paB pdB sbB : ℕ}
    (hga : Nat.beq ga 0 = false) (hgb : Nat.beq gb 0 = false)
    (hpa : Nat.beq paA 0 = false) (hpd : Nat.beq pdB 0 = false) :
    kdotDirect ⟨paA, pdA, sbA⟩ ⟨paB, pdB, sbB⟩ =
      (if Nat.beq ga 0 then (0, 0) else if Nat.beq gb 0 then (0, 0) else
        HypercubeC10Turan.KroneckerSDP.kdotSignedParts c10Spec ⟨paA, 0, sbA⟩ ⟨0, pdB, sbB⟩) := by
  unfold kdotDirect
  dsimp only
  rw [hpa, hpd, hga, hgb]
  rfl

private lemma unpackFastVec_ne_zero {g : ℕ} (hg : Nat.beq g 0 = false) :
    unpackFastVec g =
      ⟨getPolyAsc polyAscTbl g, getPolyDesc polyDescTbl g, getSumBiased sumBiasedTbl g⟩ := by
  change (if (Nat.beq g 0) = true then zeroPackedVec else _) = _
  rw [hg]
  exact cond_false_ite _ _

private lemma kdotDirect_unpackFastVec {ga gb : ℕ}
    (ha : ga < GLOBAL_ROW_COUNT) (hb : gb < GLOBAL_ROW_COUNT) :
    kdotDirect (unpackFastVec ga) (unpackFastVec gb) =
      kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl ga gb := by
  by_cases hza : ga = 0
  · subst hza
    change kdotDirect zeroPackedVec (unpackFastVec gb) = (0, 0)
    unfold kdotDirect zeroPackedVec
    rfl
  · have hza_f : Nat.beq ga 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hza
    have hnz_a := checkNonzeroVecs_sound 765 1 cert_nonzeroVecs ga (by omega)
      (by unfold GLOBAL_ROW_COUNT at ha; omega)
    rw [unpackFastVec_ne_zero hza_f]
    by_cases hzb : gb = 0
    · subst hzb
      have hub : unpackFastVec 0 = zeroPackedVec := rfl
      rw [hub]
      exact kdotDirect_eq_zero_right hza_f hnz_a.1
    · have hzb_f : Nat.beq gb 0 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hzb
      have hnz_b := checkNonzeroVecs_sound 765 1 cert_nonzeroVecs gb (by omega)
        (by unfold GLOBAL_ROW_COUNT at hb; omega)
      rw [unpackFastVec_ne_zero hzb_f]
      exact kdotDirect_eq_of_ne_zero hza_f hzb_f hnz_a.1 hnz_b.2

private lemma checkFastMaskTblSlice_sound :
    ∀ (rem start : ℕ), checkFastMaskTblSlice rem start = true →
      ∀ m : ℕ, start ≤ m → m < start + rem → isCleanQ3 m = true →
        fastMaskTbl.get m = expectedCleanMaskInfo m
  | 0, _, _, _, h1, h2, _ => by omega
  | rem + 1, start, hchk, m, h1, h2, hcl => by
    unfold checkFastMaskTblSlice at hchk
    dsimp only at hchk
    set ok := if isCleanQ3 start then
        Nat.blt (fastMaskTbl.get start).ub DIRTY_UB_SENTINEL &&
          maskInfoEq (fastMaskTbl.get start) (expectedCleanMaskInfo start)
      else Nat.beq (fastMaskTbl.get start).ub DIRTY_UB_SENTINEL
    have hok : ok = true ∧ checkFastMaskTblSlice rem (start + 1) = true := by
      cases ho : ok
      · rw [ho] at hchk; cases hchk
      · rw [ho] at hchk; exact ⟨rfl, hchk⟩
    by_cases hm : m = start
    · subst hm
      have ho1 := hok.1
      simp only [ok, hcl, ↓reduceIte, Bool.and_eq_true] at ho1
      exact maskInfoEq_eq ho1.2
    · exact checkFastMaskTblSlice_sound rem (start + 1) hok.2 m (by omega) (by omega) hcl

private lemma fastMaskTbl_clean_eq {m : ℕ} (hm : m < 4096) (hcl : isCleanQ3 m = true) :
    fastMaskTbl.get m = expectedCleanMaskInfo m := by
  by_cases h1 : m < 1024
  · exact checkFastMaskTblSlice_sound 1024 0 cert_fastMaskTbl_low m (by omega) (by omega) hcl
  · by_cases h2 : m < 2048
    · exact checkFastMaskTblSlice_sound 1024 1024 cert_fastMaskTbl_lowMid m (by omega) (by omega) hcl
    · by_cases h3 : m < 3072
      · exact checkFastMaskTblSlice_sound 1024 2048 cert_fastMaskTbl_highMid m (by omega) (by omega) hcl
      · exact checkFastMaskTblSlice_sound 1024 3072 cert_fastMaskTbl_high m (by omega) (by omega) hcl

private lemma faceSlot_lt {m : ℕ} (hm : m < 4096) (hcl : isCleanQ3 m = true) (lf : Fin 6) :
    ((getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl m)) / 1024 ^ lf.1) % 1024 < GLOBAL_ROW_COUNT := by
  rw [(q3Tables_spec_of_clean hm hcl).2.2.2, q3FacesPacked_extract]
  exact faceGidx_lt m lf

private lemma checkTightDirect_eq_checkTightLeaf {m4 : ℕ}
    (hcl : ∀ f : Fin 8, isCleanQ3 (facetMask m4 f) = true) :
    checkTightDirect
      (fastMaskTbl.get (facetMask m4 0)) (fastMaskTbl.get (facetMask m4 1))
      (fastMaskTbl.get (facetMask m4 2)) (fastMaskTbl.get (facetMask m4 3))
      (fastMaskTbl.get (facetMask m4 4)) (fastMaskTbl.get (facetMask m4 5))
      (fastMaskTbl.get (facetMask m4 6)) (fastMaskTbl.get (facetMask m4 7)) =
    checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
      (getQ3Idx q3IdxTbl (facetMask m4 0)) (getQ3Idx q3IdxTbl (facetMask m4 1))
      (getQ3Idx q3IdxTbl (facetMask m4 2)) (getQ3Idx q3IdxTbl (facetMask m4 3))
      (getQ3Idx q3IdxTbl (facetMask m4 4)) (getQ3Idx q3IdxTbl (facetMask m4 5))
      (getQ3Idx q3IdxTbl (facetMask m4 6)) (getQ3Idx q3IdxTbl (facetMask m4 7)) := by
  have heq : ∀ f : Fin 8,
      fastMaskTbl.get (facetMask m4 f) = expectedCleanMaskInfo (facetMask m4 f) :=
    fun f => fastMaskTbl_clean_eq (facetMask_lt m4 f) (hcl f)
  have hsl : ∀ (f : Fin 8) (lf : Fin 6),
      ((getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) / 1024 ^ lf.1) % 1024 <
        GLOBAL_ROW_COUNT :=
    fun f lf => faceSlot_lt (facetMask_lt m4 f) (hcl f) lf
  have hsl0 : ∀ f : Fin 8,
      Nat.mod (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1024 < GLOBAL_ROW_COUNT := by
    intro f
    have h0 := hsl f 0
    have hmod_eq : ∀ x : ℕ, (x / 1024 ^ (0 : Fin 6).1) % 1024 = Nat.mod x 1024 := fun x => by
      change (x / 1) % 1024 = x % 1024
      rw [Nat.div_one]
    rwa [hmod_eq] at h0
  have hsl1 : ∀ f : Fin 8,
      Nat.mod (Nat.div (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1024) 1024 < GLOBAL_ROW_COUNT :=
    fun f => hsl f 1
  have hsl2 : ∀ f : Fin 8,
      Nat.mod (Nat.div (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1048576) 1024 < GLOBAL_ROW_COUNT :=
    fun f => hsl f 2
  have hsl3 : ∀ f : Fin 8,
      Nat.mod (Nat.div (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1073741824) 1024 < GLOBAL_ROW_COUNT :=
    fun f => hsl f 3
  have hsl4 : ∀ f : Fin 8,
      Nat.mod (Nat.div (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1099511627776) 1024 < GLOBAL_ROW_COUNT :=
    fun f => hsl f 4
  have hsl5 : ∀ f : Fin 8,
      Nat.mod (Nat.div (getQ3Faces q3FacesTbl (getQ3Idx q3IdxTbl (facetMask m4 f))) 1125899906842624) 1024 < GLOBAL_ROW_COUNT :=
    fun f => hsl f 5
  rw [heq 0, heq 1, heq 2, heq 3, heq 4, heq 5, heq 6, heq 7]
  unfold checkTightDirect checkTightLeaf expectedCleanMaskInfo
  dsimp only
  rw [kdotDirect_unpackFastVec (hsl0 0) (hsl0 2),
      kdotDirect_unpackFastVec (hsl1 0) (hsl0 3),
      kdotDirect_unpackFastVec (hsl0 1) (hsl1 2),
      kdotDirect_unpackFastVec (hsl1 1) (hsl1 3),
      kdotDirect_unpackFastVec (hsl2 0) (hsl0 4),
      kdotDirect_unpackFastVec (hsl3 0) (hsl0 5),
      kdotDirect_unpackFastVec (hsl2 1) (hsl1 4),
      kdotDirect_unpackFastVec (hsl3 1) (hsl1 5),
      kdotDirect_unpackFastVec (hsl4 0) (hsl0 6),
      kdotDirect_unpackFastVec (hsl5 0) (hsl0 7),
      kdotDirect_unpackFastVec (hsl4 1) (hsl1 6),
      kdotDirect_unpackFastVec (hsl5 1) (hsl1 7),
      kdotDirect_unpackFastVec (hsl2 2) (hsl2 4),
      kdotDirect_unpackFastVec (hsl3 2) (hsl2 5),
      kdotDirect_unpackFastVec (hsl2 3) (hsl3 4),
      kdotDirect_unpackFastVec (hsl3 3) (hsl3 5),
      kdotDirect_unpackFastVec (hsl4 2) (hsl2 6),
      kdotDirect_unpackFastVec (hsl5 2) (hsl2 7),
      kdotDirect_unpackFastVec (hsl4 3) (hsl3 6),
      kdotDirect_unpackFastVec (hsl5 3) (hsl3 7),
      kdotDirect_unpackFastVec (hsl4 4) (hsl4 6),
      kdotDirect_unpackFastVec (hsl5 4) (hsl4 7),
      kdotDirect_unpackFastVec (hsl4 5) (hsl5 6),
      kdotDirect_unpackFastVec (hsl5 5) (hsl5 7)]
  simp only [Nat.add_eq, Nat.add_assoc]

private lemma logPowSixteen_lt (p : ℕ) : logPowSixteen p < 16 := by
  unfold logPowSixteen
  split_ifs <;> omega

private lemma hiEntryEq_eq {a b : HiEntry} (h : hiEntryEq a b = true) : a = b := by
  cases a; cases b
  simp only [hiEntryEq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

private lemma checkSixteen_getSixteen {α : Type} (f : α → Bool) (v : ℕ) (b : BucketSixteen α)
    {i : ℕ} (hi : i < 16) (hchk : checkSixteen f v b = true)
    (hnz : Nat.beq (Nat.mod (Nat.div v (2 ^ i)) 2) 0 = false) :
    f (b.getSixteen i) = true := by
  unfold checkSixteen at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩
  interval_cases i
  · have hnz0 : Nat.beq (Nat.mod v 2) 0 = false := by
      change Nat.beq (Nat.mod (v / 1) 2) 0 = false at hnz
      rwa [Nat.div_one] at hnz
    rw [hnz0, ite_eq_right (by decide)] at c0; exact c0
  · change Nat.beq (Nat.mod (Nat.div v 2) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c1; exact c1
  · change Nat.beq (Nat.mod (Nat.div v 4) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c2; exact c2
  · change Nat.beq (Nat.mod (Nat.div v 8) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c3; exact c3
  · change Nat.beq (Nat.mod (Nat.div v 16) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c4; exact c4
  · change Nat.beq (Nat.mod (Nat.div v 32) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c5; exact c5
  · change Nat.beq (Nat.mod (Nat.div v 64) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c6; exact c6
  · change Nat.beq (Nat.mod (Nat.div v 128) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c7; exact c7
  · change Nat.beq (Nat.mod (Nat.div v 256) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c8; exact c8
  · change Nat.beq (Nat.mod (Nat.div v 512) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c9; exact c9
  · change Nat.beq (Nat.mod (Nat.div v 1024) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c10; exact c10
  · change Nat.beq (Nat.mod (Nat.div v 2048) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c11; exact c11
  · change Nat.beq (Nat.mod (Nat.div v 4096) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c12; exact c12
  · change Nat.beq (Nat.mod (Nat.div v 8192) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c13; exact c13
  · change Nat.beq (Nat.mod (Nat.div v 16384) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c14; exact c14
  · change Nat.beq (Nat.mod (Nat.div v 32768) 2) 0 = false at hnz; rw [hnz, ite_eq_right (by decide)] at c15; exact c15

private lemma checkBucketList_mem {loMask ubLo : ℕ} {iLo : Q3MaskInfo} {pe : PEntry}
    {hs : List HiEntry}
    (hchk : checkBucketList fastMaskTbl fastB5Trie loMask ubLo iLo pe hs = true)
    {he : HiEntry} (hmem : he ∈ hs) (hside : sideOkYZ pe he = true) :
    checkSurvivingDirect fastMaskTbl fastB5Trie loMask ubLo iLo pe he = true := by
  induction hs with
  | nil => cases hmem
  | cons h rest ih =>
    unfold checkBucketList at hchk
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [hside, ite_eq_left rfl] at hchk
      cases hs_ok : checkSurvivingDirect fastMaskTbl fastB5Trie loMask ubLo iLo pe he
      · rw [hs_ok, ite_eq_right (by decide)] at hchk; cases hchk
      · rfl
    · by_cases hsh : sideOkYZ pe h = true
      · rw [hsh, ite_eq_left rfl] at hchk
        cases hs_ok : checkSurvivingDirect fastMaskTbl fastB5Trie loMask ubLo iLo pe h
        · rw [hs_ok, ite_eq_right (by decide)] at hchk; cases hchk
        · rw [hs_ok, ite_eq_left rfl] at hchk; exact ih hchk htail
      · have hshf : sideOkYZ pe h = false := Bool.eq_false_iff.mpr hsh
        rw [hshf, ite_eq_right (by decide)] at hchk
        exact ih hchk htail

private lemma checkAllPGridGo_mem {loMask ubLo : ℕ} {iLo : Q3MaskInfo}
    {grid : BucketSixteen (BucketSixteen (List HiEntry))} {ps : List PEntry}
    (hchk : checkAllPGridGo fastMaskTbl fastB5Trie loMask ubLo iLo grid ps = true)
    {pe : PEntry} (hmem : pe ∈ ps) :
    checkGridHi fastMaskTbl fastB5Trie loMask ubLo iLo grid pe = true := by
  induction ps with
  | nil => cases hmem
  | cons p rest ih =>
    unfold checkAllPGridGo at hchk
    cases hg : checkGridHi fastMaskTbl fastB5Trie loMask ubLo iLo grid p
    · rw [hg, ite_eq_right (by decide)] at hchk; cases hchk
    · rw [hg, ite_eq_left rfl] at hchk
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hg
      · exact ih hchk htail

private lemma checkFastRootSpec_pair {frs : FastRootSpec}
    (hfast : checkFastRootSpec fastMaskTbl fastB5Trie frs = true)
    {pe : PEntry} (hpe : pe ∈ frs.spec.pList) {he : HiEntry} (hhe : he ∈ frs.spec.hiList)
    (hvXMin : Nat.beq (Nat.mod (Nat.div pe.vXMin he.pXMin) 2) 0 = false)
    (hvXMax : Nat.beq (Nat.mod (Nat.div pe.vXMax he.pXMax) 2) 0 = false)
    (hvYMin : Nat.beq (Nat.mod (Nat.div pe.vYMin he.pYMin) 2) 0 = false)
    (hvYMax : Nat.beq (Nat.mod (Nat.div pe.vYMax he.pYMax) 2) 0 = false)
    (hvZMin : Nat.beq (Nat.mod (Nat.div pe.vZMin he.pZMin) 2) 0 = false)
    (hvZMax : Nat.beq (Nat.mod (Nat.div pe.vZMax he.pZMax) 2) 0 = false) :
    checkSurvivingDirect fastMaskTbl fastB5Trie frs.spec.loMask frs.spec.ubLo
      (fastMaskTbl.get frs.spec.loMask) pe he = true := by
  unfold checkFastRootSpec at hfast
  simp only [Bool.and_eq_true] at hfast
  have hcov := List.all_eq_true.mp hfast.1 he hhe
  unfold gridCoversOne at hcov
  simp only [Bool.and_eq_true, Nat.beq_eq, List.any_eq_true] at hcov
  rcases hcov with ⟨⟨hpXMin, hpXMax⟩, b, hb_mem, hb_eq⟩
  have hbe : he = b := hiEntryEq_eq hb_eq
  rw [← hbe] at hb_mem
  have hgrid := checkAllPGridGo_mem hfast.2 hpe
  unfold checkGridHi at hgrid
  have hv1 : Nat.beq (Nat.mod (Nat.div pe.vXMin (2 ^ logPowSixteen he.pXMin)) 2) 0 = false := by
    have hp : he.pXMin = 2 ^ logPowSixteen he.pXMin := hpXMin
    rwa [← hp]
  have hv2 : Nat.beq (Nat.mod (Nat.div pe.vXMax (2 ^ logPowSixteen he.pXMax)) 2) 0 = false := by
    have hp : he.pXMax = 2 ^ logPowSixteen he.pXMax := hpXMax
    rwa [← hp]
  have h1 := checkSixteen_getSixteen _ pe.vXMin frs.hiGrid (logPowSixteen_lt he.pXMin) hgrid hv1
  have h2 := checkSixteen_getSixteen _ pe.vXMax _ (logPowSixteen_lt he.pXMax) h1 hv2
  have hside : sideOkYZ pe he = true := by
    unfold sideOkYZ
    rw [hvYMin, hvYMax, hvZMin, hvZMax]
    rfl
  exact checkBucketList_mem h2 hb_mem hside

/-! ## Side-Facet Decomposition and Root Coverage Extraction -/

private lemma sideContrib_nil (m : ℕ) : sideContrib m [] = 0 := rfl
private lemma sideContrib_cons (m src dst : ℕ) (rest : List (ℕ × ℕ)) :
    sideContrib m ((src, dst) :: rest) = bit m src * 2 ^ dst + sideContrib m rest := rfl
private lemma extractMaskGo_nil (m p : ℕ) : extractMaskGo m p [] = 0 := rfl
private lemma extractMaskGo_cons (m p e : ℕ) (rest : List ℕ) :
    extractMaskGo m p (e :: rest) = bit m e * p + extractMaskGo m (p * 2) rest := rfl

lemma side_decomp_eq (m4 : ℕ) (s : Fin 6) :
    (sideContrib (facetMask m4 6) (loToSide.getD s.1 []) +
      sideContrib (pillarMask m4) (pilToSide.getD s.1 [])) +
      sideContrib (facetMask m4 7) (hiToSide.getD s.1 []) = facetMask m4 ⟨s.1, by omega⟩ := by
  have hfac6 : facetMask m4 6 = extractMask m4 [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19] := rfl
  have hfac7 : facetMask m4 7 = extractMask m4 [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23] := rfl
  rcases s with ⟨s, hs⟩
  interval_cases s <;>
  · rw [hfac6, hfac7]
    simp only [facetMask, pillarMask, loToSide, hiToSide, pilToSide, q4FacetEdges,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      sideContrib_cons, sideContrib_nil]
    simp only [bit_extractMask, List.length_cons, List.length_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
    simp only [extractMask, extractMaskGo_cons, extractMaskGo_nil]
    ring

private lemma checkRootHiCoverGo_sound (ubLo : ℕ) :
    ∀ (cBase : ℕ) (ms : List ℕ) (his : List HiEntry),
      checkRootHiCoverGo ubLo cBase ms his = true →
      ∀ (i : ℕ) (hi : i < ms.length),
        getQ3Ub q3UbTbl (cBase + i) ≤ ubLo →
        TARGET_NUM < 7 * ubLo + getQ3Ub q3UbTbl (cBase + i) →
        let mHi := ms[i]'hi
        ∃ he ∈ his,
          he.cHi = cBase + i ∧ he.ubHi = getQ3Ub q3UbTbl (cBase + i) ∧ he.hiMask = mHi ∧
          he.hXMin = sideContrib mHi (hiToSide.getD 0 []) ∧
          he.hXMax = sideContrib mHi (hiToSide.getD 1 []) ∧
          he.hYMin = sideContrib mHi (hiToSide.getD 2 []) ∧
          he.hYMax = sideContrib mHi (hiToSide.getD 3 []) ∧
          he.hZMin = sideContrib mHi (hiToSide.getD 4 []) ∧
          he.hZMax = sideContrib mHi (hiToSide.getD 5 []) ∧
          he.hXMin = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 0 [])) ∧
          he.pXMin = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 0 [])) ∧
          he.hXMax = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 1 [])) ∧
          he.pXMax = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 1 [])) ∧
          he.hYMin = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 2 [])) ∧
          he.pYMin = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 2 [])) ∧
          he.hYMax = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 3 [])) ∧
          he.pYMax = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 3 [])) ∧
          he.hZMin = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 4 [])) ∧
          he.pZMin = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 4 [])) ∧
          he.hZMax = scatterSideHi (extractMask mHi (hiFaceSrcEdges.getD 5 [])) ∧
          he.pZMax = 2 ^ (extractMask mHi (hiFaceSrcEdges.getD 5 []))
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | cBase, m :: restM, [], hchk, i, hi => by
    unfold checkRootHiCoverGo at hchk
    dsimp only at hchk
    set u := getQ3Ub q3UbTbl cBase
    set need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
    have hneed : need = false ∧ checkRootHiCoverGo ubLo (cBase + 1) restM [] = true := by
      cases hn : need
      · rw [hn] at hchk; exact ⟨rfl, by simpa using hchk⟩
      · rw [hn] at hchk; simp at hchk
    cases i with
    | zero =>
      intro hle hgt; exfalso
      have hnt : need = true := by
        simp only [need, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Nat.blt_eq, Nat.ble_eq]
        have hle0 : u ≤ ubLo := by simpa [u] using hle
        have hgt0 : TARGET_NUM < 7 * ubLo + u := by simpa [u] using hgt
        exact ⟨by omega, by change ¬ (7 * ubLo + u ≤ TARGET_NUM); omega⟩
      rw [hneed.1] at hnt; cases hnt
    | succ i' =>
      intro hle hgt
      have ih := checkRootHiCoverGo_sound ubLo (cBase + 1) restM [] hneed.2 i' (Nat.lt_of_succ_lt_succ hi)
      obtain ⟨he, hmem, _⟩ := ih (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt)
      cases hmem
  | cBase, m :: restM, he :: restH, hchk, i, hi => by
    unfold checkRootHiCoverGo at hchk
    dsimp only at hchk
    by_cases hmatch : he.cHi = cBase
    · have hbeq : Nat.beq he.cHi cBase = true := Nat.beq_eq.mpr hmatch
      rw [hbeq, ite_eq_left rfl] at hchk
      cases i with
      | zero =>
        intro _ _
        split at hchk
        · rename_i hok
          simp only [Bool.and_eq_true, Nat.beq_eq] at hok
          rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hUb, hMask⟩, hh0⟩, hh1⟩, hh2⟩, hh3⟩, hh4⟩, hh5⟩,
            hs0⟩, hp0⟩, hs1⟩, hp1⟩, hs2⟩, hp2⟩, hs3⟩, hp3⟩, hs4⟩, hp4⟩, hs5⟩, hp5⟩
          exact ⟨he, List.mem_cons_self, by simpa using hmatch, by simpa using hUb, hMask,
            hh0, hh1, hh2, hh3, hh4, hh5, hs0, hp0, hs1, hp1, hs2, hp2, hs3, hp3, hs4, hp4, hs5, hp5⟩
        · cases hchk
      | succ i' =>
        intro hle hgt
        split at hchk
        · have ih := checkRootHiCoverGo_sound ubLo (cBase + 1) restM restH hchk i' (Nat.lt_of_succ_lt_succ hi)
          obtain ⟨he', hmem', hspec⟩ := ih (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle)
            (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt)
          exact ⟨he', List.mem_cons_of_mem _ hmem', by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hspec⟩
        · cases hchk
    · have hbeq : Nat.beq he.cHi cBase = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact hmatch
      rw [hbeq, ite_eq_right (by decide)] at hchk
      set u := getQ3Ub q3UbTbl cBase
      set need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
      have hneed : need = false ∧ checkRootHiCoverGo ubLo (cBase + 1) restM (he :: restH) = true := by
        cases hn : need
        · rw [hn] at hchk; exact ⟨rfl, by simpa using hchk⟩
        · rw [hn] at hchk; simp at hchk
      cases i with
      | zero =>
        intro hle hgt; exfalso
        have hnt : need = true := by
          simp only [need, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            Nat.blt_eq, Nat.ble_eq]
          have hle0 : u ≤ ubLo := by simpa [u] using hle
          have hgt0 : TARGET_NUM < 7 * ubLo + u := by simpa [u] using hgt
          exact ⟨by omega, by change ¬ (7 * ubLo + u ≤ TARGET_NUM); omega⟩
        rw [hneed.1] at hnt; cases hnt
      | succ i' =>
        intro hle hgt
        have ih := checkRootHiCoverGo_sound ubLo (cBase + 1) restM (he :: restH) hneed.2 i' (Nat.lt_of_succ_lt_succ hi)
        obtain ⟨he', hmem', hspec⟩ := ih (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hle)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hgt)
        exact ⟨he', hmem', by simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hspec⟩

private lemma checkRootPCoverFast_sound {lo ubLo : ℕ} {pList : List PEntry}
    (hchk : checkRootPCoverFast lo ubLo pList = true) {p : ℕ} (hp : p < 256) :
    ∃ (idx : Fin 48) (pe : PEntry),
      pe ∈ pList ∧
      permMask lo (q3AutEdgePerms.getD idx.1 []) = lo ∧
      pe.pMask = permMask p (q3AutVertPerms.getD idx.1 []) ∧
      pe.bXMin = sideContrib lo (loToSide.getD 0 []) + sideContrib pe.pMask (pilToSide.getD 0 []) ∧
      pe.bXMax = sideContrib lo (loToSide.getD 1 []) + sideContrib pe.pMask (pilToSide.getD 1 []) ∧
      pe.bYMin = sideContrib lo (loToSide.getD 2 []) + sideContrib pe.pMask (pilToSide.getD 2 []) ∧
      pe.bYMax = sideContrib lo (loToSide.getD 3 []) + sideContrib pe.pMask (pilToSide.getD 3 []) ∧
      pe.bZMin = sideContrib lo (loToSide.getD 4 []) + sideContrib pe.pMask (pilToSide.getD 4 []) ∧
      pe.bZMax = sideContrib lo (loToSide.getD 5 []) + sideContrib pe.pMask (pilToSide.getD 5 []) ∧
      checkValidMask16 ubLo pe.bXMin pe.vXMin = true ∧
      checkValidMask16 ubLo pe.bXMax pe.vXMax = true ∧
      checkValidMask16 ubLo pe.bYMin pe.vYMin = true ∧
      checkValidMask16 ubLo pe.bYMax pe.vYMax = true ∧
      checkValidMask16 ubLo pe.bZMin pe.vZMin = true ∧
      checkValidMask16 ubLo pe.bZMax pe.vZMax = true := by
  unfold checkRootPCoverFast at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hcov := hchk.2 p (List.mem_range.mpr hp)
  rw [List.any_eq_true] at hcov
  rcases hcov with ⟨vp, hmem_vp, hbit_eq⟩
  rw [List.mem_filterMap] at hmem_vp
  rcases hmem_vp with ⟨⟨ep, vp'⟩, hmem_zip, hfilt⟩
  have hstab : permMask lo ep = lo ∧ vp' = vp := by
    by_cases he : permMask lo ep = lo
    · have hbeq : Nat.beq (permMask lo ep) lo = true := Nat.beq_eq.mpr he
      simp only [hbeq, ↓reduceIte, Option.some.injEq] at hfilt
      exact ⟨he, hfilt⟩
    · have hbeq : Nat.beq (permMask lo ep) lo = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact he
      simp [hbeq] at hfilt
  rcases hstab with ⟨hstab_lo, rfl⟩
  obtain ⟨i, hi, hget_zip⟩ := List.mem_iff_getElem.mp hmem_zip
  have hlenE : q3AutEdgePerms.length = 48 := rfl
  have hlenV : q3AutVertPerms.length = 48 := rfl
  have hi48 : i < 48 := by simp [List.length_zip, hlenE, hlenV] at hi; exact hi
  have hep_eq : q3AutEdgePerms.getD i [] = ep := by
    have h1 := congrArg Prod.fst hget_zip
    rw [List.getElem_zip] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < q3AutEdgePerms.length)]
    exact h1
  have hvp_eq : q3AutVertPerms.getD i [] = vp' := by
    have h1 := congrArg Prod.snd hget_zip
    rw [List.getElem_zip] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < q3AutVertPerms.length)]
    exact h1
  have hb1 : bit (mkBitset (pList.map PEntry.pMask)) (permMask p vp') = 1 := Nat.beq_eq.mp hbit_eq
  rw [bit_mkBitset] at hb1
  have hmem_pm : permMask p vp' ∈ pList.map PEntry.pMask := by
    by_contra hnot; rw [ite_eq_right hnot] at hb1; omega
  rcases List.mem_map.mp hmem_pm with ⟨pe, hpe_mem, hpe_eq⟩
  have hpe_ok := hchk.1 pe hpe_mem
  simp only [Nat.beq_eq] at hpe_ok
  rcases hpe_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1'⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩
  exact ⟨⟨i, hi48⟩, pe, hpe_mem, hep_eq ▸ hstab_lo, hvp_eq ▸ hpe_eq,
    hb0, hb1', hb2, hb3, hb4, hb5, hv0, hv1, hv2, hv3, hv4, hv5⟩

private lemma hiFaceSrc_lt (mHi : ℕ) (s : Fin 6) :
    extractMask mHi (hiFaceSrcEdges.getD s.1 []) < 16 := by
  have h := extractMask_lt mHi (hiFaceSrcEdges.getD s.1 [])
  have hlen : (hiFaceSrcEdges.getD s.1 []).length = 4 := by fin_cases s <;> rfl
  rw [hlen] at h; exact h

private lemma checkSurvivingDirect_sound {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    {loMask ubLo : ℕ} {pe : PEntry} {he : HiEntry}
    (hcl : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K) f) = true)
    (hmax : ∀ f : Fin 8, getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) ≤ ubLo)
    (hnotB5 : ¬ HasB5InQ4 K)
    (hlo : facetMask (q4Mask K) 6 = loMask)
    (hubLo : ubLo = getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl loMask))
    (hpil : pillarMask (q4Mask K) = pe.pMask)
    (hhi : he.hiMask = facetMask (q4Mask K) 7)
    (hubHi : he.ubHi = getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 7)))
    (hs0 : pe.bXMin + he.hXMin = facetMask (q4Mask K) 0)
    (hs1 : pe.bXMax + he.hXMax = facetMask (q4Mask K) 1)
    (hs2 : pe.bYMin + he.hYMin = facetMask (q4Mask K) 2)
    (hs3 : pe.bYMax + he.hYMax = facetMask (q4Mask K) 3)
    (hs4 : pe.bZMin + he.hZMin = facetMask (q4Mask K) 4)
    (hs5 : pe.bZMax + he.hZMax = facetMask (q4Mask K) 5)
    (hchk : checkSurvivingDirect fastMaskTbl fastB5Trie loMask ubLo (fastMaskTbl.get loMask) pe he = true) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) := by
  have hm_ub : ∀ f : Fin 8,
      (fastMaskTbl.get (facetMask (q4Mask K) f)).ub =
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) := fun f => by
    rw [fastMaskTbl_clean_eq (facetMask_lt _ f) (hcl f)]; rfl
  have hnb : ∀ f : Fin 8,
      Nat.blt ubLo (fastMaskTbl.get (facetMask (q4Mask K) f)).ub = false := fun f => by
    rw [hm_ub f, Bool.eq_false_iff, ne_eq, Nat.blt_eq]; have := hmax f; omega
  unfold checkSurvivingDirect at hchk
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  simp only [hadd, hs0, hs1, hs2, hs3, hs4, hs5,
    hnb 0, hnb 1, hnb 2, hnb 3, hnb 4, hnb 5, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases htot : ubLo + (he.ubHi +
      ((fastMaskTbl.get (facetMask (q4Mask K) 0)).ub +
      ((fastMaskTbl.get (facetMask (q4Mask K) 1)).ub +
      ((fastMaskTbl.get (facetMask (q4Mask K) 2)).ub +
      ((fastMaskTbl.get (facetMask (q4Mask K) 3)).ub +
      ((fastMaskTbl.get (facetMask (q4Mask K) 4)).ub +
       (fastMaskTbl.get (facetMask (q4Mask K) 5)).ub)))))) ≤ TARGET_NUM
  · simp only [hm_ub, hubLo, ← hlo, hubHi] at htot
    have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K) f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl f)).2.2.1.symm
    have hsum_ub : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K) f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      omega
    exact le_trans (q4_ub_bound hcl) hsum_ub
  · have hble_f : Nat.ble (ubLo + (he.ubHi +
        ((fastMaskTbl.get (facetMask (q4Mask K) 0)).ub +
        ((fastMaskTbl.get (facetMask (q4Mask K) 1)).ub +
        ((fastMaskTbl.get (facetMask (q4Mask K) 2)).ub +
        ((fastMaskTbl.get (facetMask (q4Mask K) 3)).ub +
        ((fastMaskTbl.get (facetMask (q4Mask K) 4)).ub +
         (fastMaskTbl.get (facetMask (q4Mask K) 5)).ub))))))) TARGET_NUM = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact htot
    rw [hble_f, ite_eq_right (by decide), ← hlo, hhi, checkTightDirect_eq_checkTightLeaf hcl] at hchk
    by_cases htl : checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
        (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 0)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 1))
        (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 2)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 3))
        (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 4)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 5))
        (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 6)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 7)) = true
    · exact checkTightLeaf_sound hcl htl
    · have htlf : checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
          (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 0)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 1))
          (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 2)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 3))
          (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 4)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 5))
          (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 6)) (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 7)) = false :=
        Bool.eq_false_iff.mpr htl
      rw [htlf, ite_eq_right (by decide), ← hpil] at hchk
      exact absurd (hasB5InQ4_of_evalB5Trie hchk) hnotB5

private lemma surviving_fastRoot_psi_le {frs : FastRootSpec}
    (hcov : checkRootSpecCover frs.spec = true)
    (hfast : checkFastRootSpec fastMaskTbl fastB5Trie frs = true)
    {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4)
    (hP5 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K))
    (hnotB5 : ¬ HasB5InQ4 K)
    (hlo : facetMask (q4Mask K) 6 = frs.spec.loMask)
    (hmax0 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) 6))) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) := by
  unfold checkRootSpecCover at hcov
  simp only [Bool.and_eq_true, Nat.beq_eq] at hcov
  rcases hcov with ⟨⟨⟨hcLo, hubLo⟩, hpCov⟩, hhiCov⟩
  have hcl_K : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K) f) = true := fun f => by
    rw [facetMask_q4Mask_eq]; exact isCleanQ3_of_not_hasP5InQ3 (hP5 f)
  have hmax : ∀ f : Fin 8, getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)) ≤ frs.spec.ubLo := by
    intro f; have hf := hmax0 f; rw [hlo, ← hcLo, ← hubLo] at hf; exact hf
  obtain ⟨idx, pe, hpe_mem, hstab_lo, hpe_pm,
    hb0, hb1, hb2, hb3, hb4, hb5, hv0, hv1, hv2, hv3, hv4, hv5⟩ :=
    checkRootPCoverFast_sound hpCov (pillarMask_lt _)
  set g := AutQ3.toAutQ4 (aut3OfIdx idx).inv
  set K3 := g.comap K
  have hP5_3 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K3) :=
    autQ4_preserves_clean_facets g hP5
  have hcl3 : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K3) f) = true := fun f => by
    rw [facetMask_q4Mask_eq]; exact isCleanQ3_of_not_hasP5InQ3 (hP5_3 f)
  have hnotB5_3 : ¬ HasB5InQ4 K3 := fun h => hnotB5 ((g.comap_hasB5InQ4_iff K).mp h)
  have hlp := aut3OfIdx_lo_and_pillar idx K
  have hlo3 : facetMask (q4Mask K3) 6 = frs.spec.loMask := by rw [hlp.1, hlo, hstab_lo]
  have hp3 : pillarMask (q4Mask K3) = pe.pMask := by rw [hlp.2, hpe_pm]
  have hmax3 : ∀ f : Fin 8, getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) f)) ≤ frs.spec.ubLo := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g f
    have hfac_eq : facetMask (q4Mask K3) f = q3Mask (σ.comap ((facetSubcube f').pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K3, hspec]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K f'
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K) hcl_f').2, ← facetMask_q4Mask_eq]
    exact hmax f'
  rw [← psiQ4_autQ4_inv g hK]
  by_cases hhi_prune : 7 * frs.spec.ubLo + getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) 7)) ≤ TARGET_NUM
  · have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K3) f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl3 f)).2.2.1.symm
    have hsum_le : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K3) f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      have h0 := hmax3 0; have h1 := hmax3 1; have h2 := hmax3 2
      have h3 := hmax3 3; have h4 := hmax3 4; have h5 := hmax3 5; have h6 := hmax3 6
      omega
    exact le_trans (q4_ub_bound hcl3) hsum_le
  · have hidx7 := q3Idx_spec (facetMask_lt (q4Mask K3) 7)
    simp only [hcl3 7, ↓reduceIte] at hidx7
    have hc7 : getQ3Idx q3IdxTbl (facetMask (q4Mask K3) 7) < cleanQ3Masks.length :=
      cleanQ3Masks_length ▸ hidx7.1
    have hm7_eq : cleanQ3Masks[getQ3Idx q3IdxTbl (facetMask (q4Mask K3) 7)]'hc7 = facetMask (q4Mask K3) 7 := by
      have := hidx7.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc7, Option.getD_some] at this
      exact this
    obtain ⟨he, hhe_mem, hcHi, hubHi, hhiM, hh0, hh1, hh2, hh3, hh4, hh5,
      hsh0, hp0, hsh1, hp1, hsh2, hp2, hsh3, hp3', hsh4, hp4, hsh5, hp5⟩ :=
      checkRootHiCoverGo_sound frs.spec.ubLo 0 cleanQ3Masks frs.spec.hiList hhiCov
        (getQ3Idx q3IdxTbl (facetMask (q4Mask K3) 7)) hc7
        (by simpa using hmax3 7) (by simp only [Nat.zero_add]; omega)
    rw [hm7_eq] at hhiM hh0 hh1 hh2 hh3 hh4 hh5 hsh0 hp0 hsh1 hp1 hsh2 hp2 hsh3 hp3' hsh4 hp4 hsh5 hp5
    rw [Nat.zero_add] at hcHi hubHi
    have hs : ∀ s : Fin 6,
        (sideContrib frs.spec.loMask (loToSide.getD s.1 []) + sideContrib pe.pMask (pilToSide.getD s.1 [])) +
          sideContrib (facetMask (q4Mask K3) 7) (hiToSide.getD s.1 []) =
          facetMask (q4Mask K3) ⟨s.1, by omega⟩ := fun s => by
      rw [← hlo3, ← hp3]; exact side_decomp_eq (q4Mask K3) s
    have hs0_eq : pe.bXMin + he.hXMin = facetMask (q4Mask K3) 0 := by rw [hb0, hh0]; exact hs 0
    have hs1_eq : pe.bXMax + he.hXMax = facetMask (q4Mask K3) 1 := by rw [hb1, hh1]; exact hs 1
    have hs2_eq : pe.bYMin + he.hYMin = facetMask (q4Mask K3) 2 := by rw [hb2, hh2]; exact hs 2
    have hs3_eq : pe.bYMax + he.hYMax = facetMask (q4Mask K3) 3 := by rw [hb3, hh3]; exact hs 3
    have hs4_eq : pe.bZMin + he.hZMin = facetMask (q4Mask K3) 4 := by rw [hb4, hh4]; exact hs 4
    have hs5_eq : pe.bZMax + he.hZMax = facetMask (q4Mask K3) 5 := by rw [hb5, hh5]; exact hs 5
    have hcl_lt : ∀ f : Fin 8, getQ3Idx q3IdxTbl (facetMask (q4Mask K3) f) < CLEAN_Q3_COUNT := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl3 f)).1
    have hsurv := checkFastRootSpec_pair hfast hpe_mem hhe_mem
      (by rw [hp0]; exact checkValidMask16_not_zero hv0 (hiFaceSrc_lt _ 0)
            (by rw [← hsh0, hs0_eq]; exact hcl_lt 0) (by rw [← hsh0, hs0_eq]; exact hmax3 0))
      (by rw [hp1]; exact checkValidMask16_not_zero hv1 (hiFaceSrc_lt _ 1)
            (by rw [← hsh1, hs1_eq]; exact hcl_lt 1) (by rw [← hsh1, hs1_eq]; exact hmax3 1))
      (by rw [hp2]; exact checkValidMask16_not_zero hv2 (hiFaceSrc_lt _ 2)
            (by rw [← hsh2, hs2_eq]; exact hcl_lt 2) (by rw [← hsh2, hs2_eq]; exact hmax3 2))
      (by rw [hp3']; exact checkValidMask16_not_zero hv3 (hiFaceSrc_lt _ 3)
            (by rw [← hsh3, hs3_eq]; exact hcl_lt 3) (by rw [← hsh3, hs3_eq]; exact hmax3 3))
      (by rw [hp4]; exact checkValidMask16_not_zero hv4 (hiFaceSrc_lt _ 4)
            (by rw [← hsh4, hs4_eq]; exact hcl_lt 4) (by rw [← hsh4, hs4_eq]; exact hmax3 4))
      (by rw [hp5]; exact checkValidMask16_not_zero hv5 (hiFaceSrc_lt _ 5)
            (by rw [← hsh5, hs5_eq]; exact hcl_lt 5) (by rw [← hsh5, hs5_eq]; exact hmax3 5))
    exact checkSurvivingDirect_sound hcl3 hmax3 hnotB5_3 hlo3 (by rw [hubLo, hcLo]) hp3 hhiM hubHi
      hs0_eq hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hsurv

/-! ## Assembling All 14 Shards and Headline `Q₄` Certificate Theorems -/

def allFastRoots : List FastRootSpec :=
  fastRootsOneTwoEdges ++ fastRootsThreeEdges ++ fastRootsFourEdgesSquaresClawsMatchings ++
  fastRootsFourEdgesTwoPaths ++ fastRootsFourEdgesPathFive ++ fastRootsFiveEdgesSquares ++
  fastRootsFiveEdgesSpanningLinear ++ fastRootsFiveEdgesPathSixAndSplit ++
  fastRootsFiveEdgesPathFiveEdge ++ fastRootsFiveEdgesBranched ++ fastRootsSixEdgesSquares ++
  fastRootsSixEdgesLinear ++ fastRootsSixEdgesBranched ++ fastRootsSevenEightEdges

private lemma allFastRoots_loMasks :
    allFastRoots.map (fun fr => fr.spec.loMask) = survivingRootMasks := by
  have hmap : ∀ xs : List FastRootSpec,
      xs.map (fun fr => fr.spec.loMask) = (xs.map FastRootSpec.spec).map RootSpec.loMask := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp only [allFastRoots, List.map_append, hmap,
    cert_fastSpecs_OneTwoEdges, cert_fastSpecs_ThreeEdges,
    cert_fastSpecs_FourEdgesSquaresClawsMatchings, cert_fastSpecs_FourEdgesTwoPaths,
    cert_fastSpecs_FourEdgesPathFive, cert_fastSpecs_FiveEdgesSquares,
    cert_fastSpecs_FiveEdgesSpanningLinear, cert_fastSpecs_FiveEdgesPathSixAndSplit,
    cert_fastSpecs_FiveEdgesPathFiveEdge, cert_fastSpecs_FiveEdgesBranched,
    cert_fastSpecs_SixEdgesSquares, cert_fastSpecs_SixEdgesLinear,
    cert_fastSpecs_SixEdgesBranched, cert_fastSpecs_SevenEightEdges,
    cert_rootMasks_OneTwoEdges, cert_rootMasks_ThreeEdges,
    cert_rootMasks_FourEdgesSquaresClawsMatchings, cert_rootMasks_FourEdgesTwoPaths,
    cert_rootMasks_FourEdgesPathFive, cert_rootMasks_FiveEdgesSquares,
    cert_rootMasks_FiveEdgesSpanningLinear, cert_rootMasks_FiveEdgesPathSixAndSplit,
    cert_rootMasks_FiveEdgesPathFiveEdge, cert_rootMasks_FiveEdgesBranched,
    cert_rootMasks_SixEdgesSquares, cert_rootMasks_SixEdgesLinear,
    cert_rootMasks_SixEdgesBranched, cert_rootMasks_SevenEightEdges]
  rfl

private lemma allFastRoots_covers :
    allFastRoots.all (fun fr => checkRootSpecCover fr.spec) = true := by
  have hall : ∀ xs : List FastRootSpec,
      xs.all (fun fr => checkRootSpecCover fr.spec) = (xs.map FastRootSpec.spec).all checkRootSpecCover := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hall]
  simp only [allFastRoots, List.map_append, List.all_append,
    cert_fastSpecs_OneTwoEdges, cert_fastSpecs_ThreeEdges,
    cert_fastSpecs_FourEdgesSquaresClawsMatchings, cert_fastSpecs_FourEdgesTwoPaths,
    cert_fastSpecs_FourEdgesPathFive, cert_fastSpecs_FiveEdgesSquares,
    cert_fastSpecs_FiveEdgesSpanningLinear, cert_fastSpecs_FiveEdgesPathSixAndSplit,
    cert_fastSpecs_FiveEdgesPathFiveEdge, cert_fastSpecs_FiveEdgesBranched,
    cert_fastSpecs_SixEdgesSquares, cert_fastSpecs_SixEdgesLinear,
    cert_fastSpecs_SixEdgesBranched, cert_fastSpecs_SevenEightEdges,
    cert_rootCovers_OneTwoEdges, cert_rootCovers_ThreeEdges,
    cert_rootCovers_FourEdgesSquaresClawsMatchings, cert_rootCovers_FourEdgesTwoPaths,
    cert_rootCovers_FourEdgesPathFive, cert_rootCovers_FiveEdgesSquares,
    cert_rootCovers_FiveEdgesSpanningLinear, cert_rootCovers_FiveEdgesPathSixAndSplit,
    cert_rootCovers_FiveEdgesPathFiveEdge, cert_rootCovers_FiveEdgesBranched,
    cert_rootCovers_SixEdgesSquares, cert_rootCovers_SixEdgesLinear,
    cert_rootCovers_SixEdgesBranched, cert_rootCovers_SevenEightEdges,
    Bool.and_self]

private lemma allFastRoots_checked :
    allFastRoots.all (checkFastRootSpec fastMaskTbl fastB5Trie) = true := by
  simp only [allFastRoots, List.all_append,
    checkShard_OneTwoEdges, checkShard_ThreeEdges,
    checkShard_FourEdgesSquaresClawsMatchings, checkShard_FourEdgesTwoPaths,
    checkShard_FourEdgesPathFive, checkShard_FiveEdgesSquares,
    checkShard_FiveEdgesSpanningLinear, checkShard_FiveEdgesPathSixAndSplit,
    checkShard_FiveEdgesPathFiveEdge, checkShard_FiveEdgesBranched,
    checkShard_SixEdgesSquares, checkShard_SixEdgesLinear,
    checkShard_SixEdgesBranched, checkShard_SevenEightEdges,
    Bool.and_self]

private lemma checkCanonBitTblGo_sound :
    ∀ (rem q0 : ℕ), checkCanonBitTblGo rem q0 = true →
      ∀ q : ℕ, q0 ≤ q → q < q0 + rem →
        canonBitTbl.get q = (canonQ3Bitset / (2 ^ 64) ^ q) % (2 ^ 64)
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, q0, hchk, q, h1, h2 => by
    unfold checkCanonBitTblGo at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      by_cases hqq : q = q0
      · subst hqq
        exact @Nat.beq_eq _ _ |>.mp hok
      · exact checkCanonBitTblGo_sound rem (q0 + 1) hchk q (by omega) (by omega)
    · cases hchk

private lemma getCanonBit_eq_bit {k : ℕ} (hk : k < 4096) :
    getCanonBit k = bit canonQ3Bitset k := by
  have hq : k / 64 < 64 := by omega
  have hchunk := checkCanonBitTblGo_sound 64 0 cert_canonBitTbl (k / 64) (Nat.zero_le _) (by omega)
  unfold getCanonBit
  have hmod64 : k % 64 < 64 := Nat.mod_lt _ (by decide)
  have hdiv_eq : Nat.mod (Nat.div (canonBitTbl.get (Nat.div k 64)) (Nat.pow 2 (Nat.mod k 64))) 2 =
      ((canonBitTbl.get (k / 64)) / 2 ^ (k % 64)) % 2 := rfl
  rw [hdiv_eq, hchunk]
  have hpow64 : ((2 : ℕ) ^ 64) ^ (k / 64) = 2 ^ (64 * (k / 64)) := (pow_mul 2 64 (k / 64)).symm
  rw [hpow64, bit_eq]
  set X := canonQ3Bitset / 2 ^ (64 * (k / 64))
  set r := k % 64
  have hk_decomp : k = 64 * (k / 64) + r := (Nat.div_add_mod k 64).symm
  conv_rhs => rw [hk_decomp, pow_add, ← Nat.div_div_eq_div_mul]
  change ((X % 2 ^ 64) / 2 ^ r) % 2 = (X / 2 ^ r) % 2
  have hX : X = X % 2 ^ 64 + 2 ^ 64 * (X / 2 ^ 64) := (Nat.mod_add_div X (2 ^ 64)).symm
  have h64 : (2 : ℕ) ^ 64 = 2 ^ r * (2 * 2 ^ (63 - r)) := by
    have : 64 = r + (1 + (63 - r)) := by omega
    conv_lhs => rw [this, pow_add, pow_add, pow_one]
  conv_rhs => rw [hX]
  have hmul_assoc : 2 ^ 64 * (X / 2 ^ 64) = (2 * 2 ^ (63 - r) * (X / 2 ^ 64)) * 2 ^ r := by
    rw [h64]; ring
  rw [hmul_assoc, Nat.add_mul_div_right _ _ (pow_pos (by decide) r)]
  have hmod2 : ((X % 2 ^ 64) / 2 ^ r + 2 * 2 ^ (63 - r) * (X / 2 ^ 64)) % 2 =
      ((X % 2 ^ 64) / 2 ^ r) % 2 := by
    have : 2 * 2 ^ (63 - r) * (X / 2 ^ 64) = (2 ^ (63 - r) * (X / 2 ^ 64)) * 2 := by ring
    rw [this, Nat.add_mul_mod_self_right]
  exact hmod2.symm

private lemma canonQ3Bitset_eq_mkBitset : canonQ3Bitset = mkBitset canonQ3Masks := by
  have h : checkBitsetsMatch = true := cert_bitsetsMatch
  unfold checkBitsetsMatch at h
  exact Nat.beq_eq.mp h

private lemma checkCanonCoverWitnessGo_sound :
    ∀ (start : ℕ) (ms : List ℕ),
      checkCanonCoverWitnessGo start ms = true →
      ∀ (i : ℕ) (hi : i < ms.length),
        ∃ idx : Fin 48,
          permMask (ms[i]'hi) (q3AutEdgePerms.getD idx.1 []) ∈ canonQ3Masks
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | start, m :: rest, hchk, i, hi => by
    unfold checkCanonCoverWitnessGo at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hok
      cases i with
      | zero =>
        have hperm_eq : q3AutEdgePermsPlain = q3AutEdgePerms := cert_q3AutPermsEq
        set w := Nat.mod (Nat.div (canonWitTbl.get (Nat.div start 32)) (Nat.pow 64 (Nat.mod start 32))) 64
        have hok_split : Nat.blt w 48 = true ∧
            Nat.beq (getCanonBit (permMask m (q3AutEdgePermsPlain.getD w []))) 1 = true :=
          (Bool.and_eq_true _ _).mp hok
        have hw48 : w < 48 := Nat.blt_eq.mp hok_split.1
        have hb1 : getCanonBit (permMask m (q3AutEdgePermsPlain.getD w [])) = 1 :=
          Nat.beq_eq.mp hok_split.2
        rw [hperm_eq] at hb1
        have hp := q3AutEdgePerms_isPerm ⟨w, hw48⟩
        have hpm_lt : permMask m (q3AutEdgePerms.getD w []) < 4096 :=
          (permMask_perm_spec hp.1 hp.2 m).1
        rw [getCanonBit_eq_bit hpm_lt, canonQ3Bitset_eq_mkBitset, bit_mkBitset] at hb1
        have hmem : permMask m (q3AutEdgePerms.getD w []) ∈ canonQ3Masks := by
          by_contra hnot; rw [ite_eq_right hnot] at hb1; omega
        exact ⟨⟨w, hw48⟩, hmem⟩
      | succ i' =>
        exact checkCanonCoverWitnessGo_sound (start + 1) rest hchk i' (Nat.lt_of_succ_lt_succ hi)
    · cases hchk

/-- Main clean-`Q₄` certificate soundness: every subgraph `K ≤ hypercubeGraph 4` whose 8 `Q₃`-facets
are `P₅`-clean and which is `B₅`-free satisfies `psiQ4 (q4Mask K) ≤ TARGET_NUM = 1698693`. -/
theorem clean_q4_psi_le {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4)
    (hP5 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K))
    (hnotB5 : ¬ HasB5InQ4 K) :
    psiQ4 (q4Mask K) ≤ (TARGET_NUM : ℤ) := by
  obtain ⟨fStar, _, hfStar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 8))
      (fun f => getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) f)))
      ⟨0, Finset.mem_univ _⟩
  have hcl_K : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K) f) = true := fun f => by
    rw [facetMask_q4Mask_eq]; exact isCleanQ3_of_not_hasP5InQ3 (hP5 f)
  set g1 := moveFacetToLo fStar
  set K1 := g1.comap K
  have hK1 : K1 ≤ hypercubeGraph 4 := g1.comap_le_hypercube hK
  have hP5_1 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K1) :=
    autQ4_preserves_clean_facets g1 hP5
  have hcl_K1 : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K1) f) = true := fun f => by
    rw [facetMask_q4Mask_eq]; exact isCleanQ3_of_not_hasP5InQ3 (hP5_1 f)
  have hnotB5_1 : ¬ HasB5InQ4 K1 := fun h => hnotB5 ((g1.comap_hasB5InQ4_iff K).mp h)
  have hlo1_ub : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K) fStar)) := by
    obtain ⟨σ, hspec⟩ := moveFacetToLo_maps_lo fStar
    have hfac_eq : facetMask (q4Mask K1) 6 = q3Mask (σ.comap ((facetSubcube fStar).pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K1, g1, hspec]
    have hcl_f : isCleanQ3 (q3Mask ((facetSubcube fStar).pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K fStar
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube fStar).pullback K) hcl_f).2, ← facetMask_q4Mask_eq]
  have hmax1 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g1 f
    have hfac_eq : facetMask (q4Mask K1) f = q3Mask (σ.comap ((facetSubcube f').pullback K)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K1, hspec]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K f'
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K) hcl_f').2,
      ← facetMask_q4Mask_eq, hlo1_ub]
    exact hfStar_max f' (Finset.mem_univ _)
  have hidx1 := q3Idx_spec (facetMask_lt (q4Mask K1) 6)
  simp only [hcl_K1 6, ↓reduceIte] at hidx1
  have hc1 : getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6) < cleanQ3Masks.length :=
    cleanQ3Masks_length ▸ hidx1.1
  have hm1_eq : cleanQ3Masks[getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)]'hc1 = facetMask (q4Mask K1) 6 := by
    have := hidx1.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1, Option.getD_some] at this
    exact this
  obtain ⟨idxCan, hcan_mem⟩ :=
    checkCanonCoverWitnessGo_sound 0 cleanQ3Masks cert_canonCoverage _ hc1
  rw [hm1_eq] at hcan_mem
  set g2 := AutQ3.toAutQ4 (aut3OfIdx idxCan).inv
  set K2 := g2.comap K1
  have hK2 : K2 ≤ hypercubeGraph 4 := g2.comap_le_hypercube hK1
  have hP5_2 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K2) :=
    autQ4_preserves_clean_facets g2 hP5_1
  have hcl_K2 : ∀ f : Fin 8, isCleanQ3 (facetMask (q4Mask K2) f) = true := fun f => by
    rw [facetMask_q4Mask_eq]; exact isCleanQ3_of_not_hasP5InQ3 (hP5_2 f)
  have hnotB5_2 : ¬ HasB5InQ4 K2 := fun h => hnotB5_1 ((g2.comap_hasB5InQ4_iff K1).mp h)
  have hlo2_eq : facetMask (q4Mask K2) 6 =
      permMask (facetMask (q4Mask K1) 6) (q3AutEdgePerms.getD idxCan.1 []) :=
    (aut3OfIdx_lo_and_pillar idxCan K1).1
  have hlo2_can : facetMask (q4Mask K2) 6 ∈ canonQ3Masks := hlo2_eq ▸ hcan_mem
  have hlo2_ub : getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) =
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K1) 6)) := by
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g2 6
    have hf'6 : f' = 6 := by
      have hcoord : ∀ x : QVert 3, g2.apply ((facetSubcube 6).vertex x) 3 = false := by
        intro x
        dsimp only [g2, AutQ3.toAutQ4, AutQ.apply, Equiv.coe_fn_mk]
        have h3 : ¬ ((3 : Fin 4).1 < 3) := by decide
        simp only [h3, ↓reduceDIte, Bool.xor_false]
        rw [(facetSubcube 6).vertex_other x (by
          intro j hj; have hv := congrArg Fin.val hj
          change (rem3Of4 ⟨(6 : Fin 8).1 / 2, by omega⟩ j).1 = 3 at hv
          rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)]
        simp [facetSubcube]
      have hconst : ∀ y : QVert 3, (facetSubcube f').vertex y 3 = false := by
        intro y
        have := congrFun (hspec (σ.inv.apply y)) 3
        rw [σ.apply_apply_inv, hcoord] at this; exact this.symm
      have hdiv : f'.1 / 2 = 3 := by
        by_contra hne
        have hmem : ∃ j : Fin 3, (facetSubcube f').dirs j = 3 := by
          refine ⟨2, Fin.ext ?_⟩
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ 2).1 = 3
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; rfl
        rcases hmem with ⟨j, hj⟩
        have hT := hconst (fun _ => true)
        rw [← hj, (facetSubcube f').vertex_dirs] at hT; cases hT
      have hmod : f'.1 % 2 = 0 := by
        have hF := hconst (fun _ => false)
        rw [(facetSubcube f').vertex_other _ (by
          intro j hj; have hv := congrArg Fin.val hj
          change (rem3Of4 ⟨f'.1 / 2, by omega⟩ j).1 = 3 at hv
          rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega)] at hF
        simp only [facetSubcube, hdiv] at hF
        by_cases h1 : f'.1 % 2 = 1 <;> simp_all
      exact Fin.ext (by omega)
    subst hf'6
    have hfac_eq : facetMask (q4Mask K2) 6 = q3Mask (σ.comap ((facetSubcube 6).pullback K1)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K2, hspec]
    have hcl6 : isCleanQ3 (q3Mask ((facetSubcube 6).pullback K1)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K1 6
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube 6).pullback K1) hcl6).2, ← facetMask_q4Mask_eq]
  have hmax2 : ∀ f : Fin 8,
      getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) f)) ≤
        getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) := by
    intro f
    obtain ⟨f', σ, hspec⟩ := autQ4_facet_pullback g2 f
    have hfac_eq : facetMask (q4Mask K2) f = q3Mask (σ.comap ((facetSubcube f').pullback K1)) := by
      rw [facetMask_q4Mask_eq]
      exact q3Mask_eq_of_adj_iff fun u v => by simp only [OrientedSubcube.pullback, AutQ.comap, K2, hspec]
    have hcl_f' : isCleanQ3 (q3Mask ((facetSubcube f').pullback K1)) = true := by
      rw [← facetMask_q4Mask_eq]; exact hcl_K1 f'
    rw [hfac_eq, (q3Ub_autQ3_inv σ ((facetSubcube f').pullback K1) hcl_f').2,
      ← facetMask_q4Mask_eq, hlo2_ub]
    exact hmax1 f'
  rw [← psiQ4_autQ4_inv g1 hK, ← psiQ4_autQ4_inv g2 hK1]
  by_cases hsurv : facetMask (q4Mask K2) 6 ∈ survivingRootMasks
  · rw [← allFastRoots_loMasks] at hsurv
    rcases List.mem_map.mp hsurv with ⟨frs, hfrs_mem, hfrs_lo⟩
    have hcov_frs := List.all_eq_true.mp allFastRoots_covers frs hfrs_mem
    have hchk_frs := List.all_eq_true.mp allFastRoots_checked frs hfrs_mem
    exact surviving_fastRoot_psi_le hcov_frs hchk_frs hK2 hP5_2 hnotB5_2 hfrs_lo.symm hmax2
  · have hpr := cert_prunedRoots
    unfold checkPrunedRoots at hpr
    have hp1 := List.all_eq_true.mp hpr _ hlo2_can
    have hnot_c : survivingRootMasks.contains (facetMask (q4Mask K2) 6) = false := by
      simp [hsurv]
    rw [hnot_c, ite_eq_right (by decide), Nat.ble_eq] at hp1
    change 8 * getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) 6)) ≤ TARGET_NUM at hp1
    have hub_eq : ∀ f : Fin 8,
        q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K2) f) =
          (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl (facetMask (q4Mask K2) f)) : ℤ) := fun f =>
      (q3Tables_spec_of_clean (facetMask_lt _ f) (hcl_K2 f)).2.2.1.symm
    have hsum_le : ∑ f : Fin 8, q3UbInt f1EmptyRows f1EdgeRows u2Table (facetMask (q4Mask K2) f) ≤
        (TARGET_NUM : ℤ) := by
      simp only [Fin.sum_univ_eight, hub_eq]
      have h0 := hmax2 0; have h1 := hmax2 1; have h2 := hmax2 2
      have h3 := hmax2 3; have h4 := hmax2 4; have h5 := hmax2 5; have h7 := hmax2 7
      omega
    exact le_trans (q4_ub_bound hcl_K2) hsum_le

/-- Universal `Q₄` subcube inequality (clean or dirty): for every subgraph `K ≤ hypercubeGraph 4`,
`psiQ4 (q4Mask K) ≤ TARGET_NUM + G_DIRTY * (dirtyQ3Count4 K + if HasB5InQ4 K then 1 else 0)`. -/
theorem any_subcube_q4_psi_le {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    [Decidable (HasB5InQ4 K)] (hK : K ≤ hypercubeGraph 4) :
    psiQ4 (q4Mask K) ≤
      (TARGET_NUM : ℤ) + (G_DIRTY : ℤ) * ((dirtyQ3Count4 K : ℤ) + if HasB5InQ4 K then 1 else 0) := by
  by_cases hpen : dirtyQ3Count4 K = 0 ∧ ¬ HasB5InQ4 K
  · rcases hpen with ⟨hd0, hnb5⟩
    rw [hd0, ite_eq_right hnb5]
    simp only [Nat.cast_zero, add_zero, mul_zero]
    have hP5 : ∀ f : Fin 8, ¬ HasP5InQ3 ((facetSubcube f).pullback K) := by
      intro f hf
      have hcard_pos : 0 < dirtyQ3Count4 K := by
        classical
        unfold dirtyQ3Count4
        exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
      omega
    exact clean_q4_psi_le hK hP5 hnb5
  · have hpen_ge1 : (1 : ℤ) ≤ (dirtyQ3Count4 K : ℤ) + if HasB5InQ4 K then 1 else 0 := by
      by_cases hb5 : HasB5InQ4 K
      · rw [ite_eq_left hb5]
        have : (0 : ℤ) ≤ (dirtyQ3Count4 K : ℤ) := Nat.cast_nonneg _
        omega
      · rw [ite_eq_right hb5]
        have hne0 : dirtyQ3Count4 K ≠ 0 := fun h0 => hpen ⟨h0, hb5⟩
        have : (1 : ℤ) ≤ (dirtyQ3Count4 K : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
        omega
    have hedge_le : (∑ f : Fin 8, ((SCALE_S2 * popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ)) ≤
        (DENOM : ℤ) := by
      have h1 : ∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) ≤ 96 := by
        calc ∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f)
            ≤ ∑ _f : Fin 8, 12 := Finset.sum_le_sum fun f _ => popcountN_le 12 _
          _ = 96 := by decide
      have h2 : (∑ f : Fin 8, ((SCALE_S2 * popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * ((∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, ← Finset.mul_sum, Nat.cast_sum]
      rw [h2]
      have h1Z : ((∑ f : Fin 8, popcountN 12 (facetMask (q4Mask K) f) : ℕ) : ℤ) ≤ 96 := by
        exact_mod_cast h1
      have hden : (SCALE_S2 : ℤ) * 96 = (DENOM : ℤ) := by decide
      nlinarith
    have hq1_le : (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) ≤
        96 * (D1_INT : ℤ) := by
      have hf : ∀ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) ≤ 12 * (D1_INT : ℤ) := by
        intro f
        rw [facetMask_q4Mask_eq, q1ScoreQ3_eq_sum_edge1]
        calc ∑ idx : Fin 12, M1 _ _ _
            ≤ ∑ _idx : Fin 12, (D1_INT : ℤ) :=
              Finset.sum_le_sum fun idx _ => M1_le_D1 (q1Bit_lt _ _) (extQ1Mask_lt _ _ _) (extQ1Mask_lt _ _ _)
          _ = 12 * (D1_INT : ℤ) := by simp
      calc ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)
          ≤ ∑ _f : Fin 8, 12 * (D1_INT : ℤ) := Finset.sum_le_sum fun f _ => hf f
        _ = 96 * (D1_INT : ℤ) := by simp; ring
    have hq2_le : 4 * q4Q2Score (q4Mask K) ≤ 96 * (D2_INT : ℤ) := by
      have h1 : q4Q2Score (q4Mask K) ≤ 24 * (D2_INT : ℤ) := by
        unfold q4Q2Score
        calc ∑ idx : Fin 24, M2 _ _
            ≤ ∑ _idx : Fin 24, (D2_INT : ℤ) :=
              Finset.sum_le_sum fun idx _ => M2_le_D2 _ _ (faceGidx_lt _ _) (faceGidx_lt _ _)
          _ = 24 * (D2_INT : ℤ) := by simp
      linarith
    have hpsi_le : psiQ4 (q4Mask K) ≤ (DENOM : ℤ) + 96 * (D1_INT : ℤ) + 96 * (D2_INT : ℤ) := by
      unfold psiQ4 q3BaseInt
      have hmul : ∀ a b : ℕ, a.mul b = a * b := fun _ _ => rfl
      simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast, hmul]
      linarith
    have hg_eq : (DENOM : ℤ) + 96 * (D1_INT : ℤ) + 96 * (D2_INT : ℤ) = (TARGET_NUM : ℤ) + (G_DIRTY : ℤ) := by
      decide
    have hg_pos : (0 : ℤ) ≤ (G_DIRTY : ℤ) := by decide
    nlinarith

end HypercubeC10Turan
