/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/-- Adjacency relation for the 6-vertex double star with centers `0, 1`,
leaves `2, 3` at `0`, and leaves `4, 5` at `1`. -/
private def doubleStarAdj (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3)) ||
  (u == 1 && (v == 4 || v == 5)) ||
  (v == 1 && (u == 4 || u == 5))

private def doubleStar : SimpleGraph (Fin 6) where
  Adj u v := doubleStarAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

private instance : DecidableRel doubleStar.Adj :=
  fun u v => inferInstanceAs (Decidable (doubleStarAdj u v = true))

private def doubleStarX : Finset (Fin 6) := {0, 4, 5}

private lemma doubleStar_connected : doubleStar.Connected := by
  have h01 : doubleStar.Reachable 0 1 := (show doubleStar.Adj 0 1 by decide).reachable
  have h0 : ∀ v : Fin 6, doubleStar.Reachable 0 v := by
    rintro ⟨v, hv⟩
    match v with
    | 0 => exact SimpleGraph.Reachable.refl 0
    | 1 => exact h01
    | 2 => exact (show doubleStar.Adj 0 2 by decide).reachable
    | 3 => exact (show doubleStar.Adj 0 3 by decide).reachable
    | 4 => exact h01.trans (show doubleStar.Adj 1 4 by decide).reachable
    | 5 => exact h01.trans (show doubleStar.Adj 1 5 by decide).reachable
  refine ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma doubleStar_degreeSequence :
    degreeSequence doubleStar = [1, 1, 1, 1, 3, 3] := by
  unfold degreeSequence
  have hmult : (Finset.univ.val.map fun v : Fin 6 => doubleStar.degree v) =
      ({1, 1, 1, 1, 3, 3} : Multiset ℕ) := by
    decide
  rw [hmult]
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Multiset.pairwise_sort _ _) (by decide) ?_
  exact Multiset.coe_eq_coe.mp (Multiset.sort_eq ({1, 1, 1, 1, 3, 3} : Multiset ℕ) (· ≤ ·))

private lemma doubleStar_matchingNumber_le_two : doubleStar.matchingNumber ≤ 2 := by
  classical
  unfold matchingNumber
  apply csSup_le
  · refine ⟨(0 : ℝ), ⟨⊥, ?_, ?_⟩⟩
    · intro v hv
      simp at hv
    · simp
  · rintro _ ⟨M, hM, rfl⟩
    dsimp only
    suffices hcard : M.edgeSet.toFinset.card ≤ 2 by exact_mod_cast hcard
    let E0 := M.edgeSet.toFinset.filter (fun e => (0 : Fin 6) ∈ e)
    let E1 := M.edgeSet.toFinset.filter (fun e => (1 : Fin 6) ∈ e)
    have h_edge_01 : ∀ u v : Fin 6, doubleStar.Adj u v → u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1 := by
      decide
    have hcov : M.edgeSet.toFinset ⊆ E0 ∪ E1 := by
      intro e he
      have heG : e ∈ doubleStar.edgeSet := M.edgeSet_subset (Set.mem_toFinset.mp he)
      induction e using Sym2.ind with
      | _ u v =>
        rcases h_edge_01 u v heG with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_right _ _⟩)
    have hle1 : ∀ v : Fin 6, (M.edgeSet.toFinset.filter (fun e => v ∈ e)).card ≤ 1 := by
      intro v
      refine Finset.card_le_one.mpr ?_
      intro e₁ he₁ e₂ he₂
      obtain ⟨he₁M, hv₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂M, hv₂⟩ := Finset.mem_filter.mp he₂
      rw [Set.mem_toFinset] at he₁M he₂M
      obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
      obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
      rw [Subgraph.mem_edgeSet] at he₁M he₂M
      rw [hM.eq_of_adj_left he₁M he₂M]
    calc M.edgeSet.toFinset.card
        ≤ (E0 ∪ E1).card := Finset.card_le_card hcov
      _ ≤ E0.card + E1.card := Finset.card_union_le E0 E1
      _ ≤ 1 + 1 := Nat.add_le_add (hle1 0) (hle1 1)
      _ = 2 := rfl

/--
WOWII Conjecture 128 claims that for a connected bipartite graph $G$ with sides $X$ and $Y$,
$|X| \le |Y|$,
$$\mu(G) \ge \min\{\mathrm{freq}(\delta(G)), \mathrm{freq}(\sigma(G)), \Delta(Y)\},$$
where $\mu(G)$ is the matching number, $\mathrm{freq}(k)$ is the number of vertices of degree $k$,
$\delta(G)$ and $\sigma(G)$ are the smallest and second smallest entries of the degree sequence,
and $\Delta(Y)$ is the largest degree of a vertex of $Y$.

The claim is false.
-/
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  intro hall
  have h1 := hall (Fin 6) doubleStar doubleStarX doubleStar_connected
    (by decide) (by decide) (by decide)
  dsimp only at h1
  rw [doubleStar_degreeSequence] at h1
  have hfreq : (Finset.univ.filter fun v : Fin 6 => doubleStar.degree v = 1).card = 4 := by decide
  have hsup : doubleStarXᶜ.sup (fun v : Fin 6 => doubleStar.degree v) = 3 := by decide
  simp only [List.getD_cons_zero, List.getD_cons_succ, hfreq, hsup] at h1
  have hmu : doubleStar.matchingNumber ≤ 2 := doubleStar_matchingNumber_le_two
  norm_num at h1
  linarith

end WrittenOnTheWallII.GraphConjecture128
