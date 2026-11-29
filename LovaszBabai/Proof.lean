/-
Copyright 2026 Eonwoo Yoo.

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

public import LovaszBabai.Defs
import Mathlib

/-!
# Babai (1979): Long cycles in vertex-transitive graphs

This file proves `LovaszConjecture.lovasz_conjecture.variants.babai`: every finite connected
vertex-transitive graph on $n \ge 3$ vertices contains a cycle of length at least $\sqrt{3n}$.

The proof follows Babai (1979) and Watkins (1970):
1. Vertex-transitivity and connectedness with $n \ge 3$ imply regularity of degree $d \ge 2$.
2. If $d = 2$, a longest simple path closes into a Hamiltonian cycle of length $n \ge \sqrt{3n}$.
3. If $d \ge 3$, minimum-boundary atoms show that $G$ is $3$-connected.
4. By Menger's theorem (proved by edge-deletion induction), any two longest cycles in a
   $3$-connected graph share at least $3$ vertices.
5. Double counting $|C \cap \varphi(C)|$ over all $\varphi \in \mathrm{Aut}(G)$ yields
   $3n \le |C|^2$, hence $\sqrt{3n} \le |C|$.
-/

open SimpleGraph

namespace BabaiLongCycles

section WalkHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Any cycle has length at least 3. -/
lemma isCycle_three_le_length {v : V} {c : G.Walk v v} (hc : c.IsCycle) : 3 ≤ c.length := by
  by_contra h
  push Not at h
  rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, p⟩⟩⟩
  · exact hc.ne_nil rfl
  · exact G.loopless.irrefl _ h1
  · have htr := hc.isTrail.edges_nodup
    simp [Walk.edges, Sym2.eq_swap] at htr
  · simp [Walk.length] at h
    omega

/-- On a cycle `c`, the number of distinct vertices equals `c.length`. -/
lemma isCycle_support_toFinset_card [DecidableEq V] {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have heq : c.support.toFinset = c.support.tail.toFinset := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons h p =>
      ext x
      simp only [Walk.support_cons, List.tail_cons, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      constructor
      · rintro (rfl | hx)
        · exact p.end_mem_support
        · exact hx
      · exact Or.inr
  rw [heq, List.toFinset_card_of_nodup hnd]
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons h p =>
    simp [Walk.length_support]

/-- Gluing two paths that intersect only at their shared endpoint yields a path. -/
lemma isPath_append_of_inter_eq {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ v, v ∈ p.support → v ∈ q.support → v = b) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hxq : x ∈ q.support := List.mem_of_mem_tail hy
  have hxb : x = b := hinter x hx hxq
  subst hxb
  cases q with
  | nil => simp at hy
  | cons hadj q' =>
    have hnd := hq.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    simp only [Walk.support_cons, List.tail_cons] at hy
    exact hnd.1 hy

/-- Closing two internally disjoint paths between distinct vertices `a` and `b`
of total length at least `3` produces a cycle. -/
lemma isCycle_append_of_inter_eq {a b : V} {p : G.Walk a b} {q : G.Walk b a}
    (hab : a ≠ b) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : 3 ≤ p.length + q.length)
    (hinter : ∀ v, v ∈ p.support → v ∈ q.support → v = a ∨ v = b) :
    (p.append q).IsCycle := by
  rw [Walk.isCycle_def]
  have hne : p.append q ≠ Walk.nil := by
    intro h
    have : (p.append q).length = 0 := by rw [h]; rfl
    rw [Walk.length_append] at this
    omega
  have hsup_tail : (p.append q).support.tail = p.support.tail ++ q.support.tail := by
    cases p with
    | nil => exact absurd rfl hab
    | cons hadj p' =>
      simp [Walk.support_append]
  have hnodup_tail : (p.append q).support.tail.Nodup := by
    rw [hsup_tail]
    refine List.nodup_append.mpr ⟨hp.support_nodup.tail, hq.support_nodup.tail, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxp : x ∈ p.support := List.mem_of_mem_tail hx
    have hxq : x ∈ q.support := List.mem_of_mem_tail hy
    rcases hinter x hxp hxq with rfl | rfl
    · cases p with
      | nil => exact absurd rfl hab
      | cons hadj p' =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        simp only [Walk.support_cons, List.tail_cons] at hx
        exact hnd.1 hx
    · cases q with
      | nil => exact absurd rfl hab
      | cons hadj q' =>
        have hnd := hq.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        simp only [Walk.support_cons, List.tail_cons] at hy
        exact hnd.1 hy
  have htrail : (p.append q).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append]
    refine List.nodup_append.mpr ⟨hp.isTrail.edges_nodup, hq.isTrail.edges_nodup, ?_⟩
    intro e hep f heq hef
    subst hef
    induction e using Sym2.ind with
    | _ u v =>
    have hu_p : u ∈ p.support := Walk.fst_mem_support_of_mem_edges p hep
    have hv_p : v ∈ p.support := Walk.snd_mem_support_of_mem_edges p hep
    have hu_q : u ∈ q.support := Walk.fst_mem_support_of_mem_edges q heq
    have hv_q : v ∈ q.support := Walk.snd_mem_support_of_mem_edges q heq
    have huv : u ≠ v := G.ne_of_adj (Walk.adj_of_mem_edges p hep)
    have hpair : s(u, v) = s(a, b) := by
      rcases hinter u hu_p hu_q with rfl | rfl <;>
      rcases hinter v hv_p hv_q with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huv
    rw [hpair] at hep heq
    have edge_ab_len_one : ∀ {x y : V} (w : G.Walk x y), w.IsPath → s(x, y) ∈ w.edges →
        w.length = 1 := by
      intro x y w hw hedge
      cases w with
      | nil => simp at hedge
      | @cons x z y hadj w' =>
        simp only [Walk.edges_cons, List.mem_cons] at hedge
        rcases hedge with heq' | hmem'
        · have hyz : y = z := by
            rw [Sym2.eq_iff] at heq'
            rcases heq' with ⟨_, rfl⟩ | ⟨h1, h2⟩
            · rfl
            · exact absurd h1 (G.ne_of_adj hadj)
          subst hyz
          cases w' with
          | nil => rfl
          | cons hadj2 w'' =>
            have hnd := hw.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exfalso
            exact hnd.2.1 (Walk.end_mem_support w'')
        · have hx_in : x ∈ w'.support := Walk.fst_mem_support_of_mem_edges w' hmem'
          have hnd := hw.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact absurd hx_in hnd.1
    have hp1 : p.length = 1 := edge_ab_len_one p hp hep
    have hq1 : q.length = 1 := edge_ab_len_one q hq (by rw [Sym2.eq_swap]; exact heq)
    omega
  exact ⟨htrail, hne, hnodup_tail⟩

/-- Extract the minimal prefix of a walk `p` ending at the first vertex satisfying `P`. -/
lemma walk_prefix_first_in (P : V → Prop) [DecidablePred P] {a b : V} (p : G.Walk a b)
    (h : ∃ w ∈ p.support, P w) :
    ∃ (w : V) (q : G.Walk a w),
      P w ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ z ∈ q.support, z ≠ w → ¬ P z) ∧
      (p.IsPath → q.IsPath) := by
  induction p with
  | nil =>
    rcases h with ⟨w, hw, hPw⟩
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    refine ⟨_, Walk.nil, hPw, by simp, by simp, ?_, fun _ => Walk.IsPath.nil⟩
    intro z hz hne
    simp at hz
    exact absurd hz hne
  | @cons a c b hadj p' ih =>
    by_cases hPa : P a
    · refine ⟨a, Walk.nil, hPa, ?_, by simp, ?_, fun _ => Walk.IsPath.nil⟩
      · intro z hz; simp at hz; subst hz; simp
      · intro z hz hne; simp at hz; exact absurd hz hne
    · have h' : ∃ w ∈ p'.support, P w := by
        rcases h with ⟨w, hw, hPw⟩
        simp only [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact absurd hPw hPa
        · exact ⟨w, hw', hPw⟩
      rcases ih h' with ⟨w, q', hPw, hsup, hedg, hfirst, hpath⟩
      refine ⟨w, Walk.cons hadj q', hPw, ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hsup z hz')
      · intro e he
        simp only [Walk.edges_cons, List.mem_cons] at he ⊢
        rcases he with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (hedg e he')
      · intro z hz hzw
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hPa
        · exact hfirst z hz' hzw
      · intro hp
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp ⊢
        refine ⟨fun ha => hp.1 (hsup a ha), ?_⟩
        exact (hpath ((Walk.isPath_def p').mpr hp.2)).support_nodup

/-- Extract the minimal suffix of a walk `p` starting at the last vertex satisfying `P`. -/
lemma walk_suffix_last_in (P : V → Prop) [DecidablePred P] {a b : V} (p : G.Walk a b)
    (h : ∃ w ∈ p.support, P w) :
    ∃ (w : V) (q : G.Walk w b),
      P w ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ z ∈ q.support, z ≠ w → ¬ P z) ∧
      (p.IsPath → q.IsPath) := by
  have hrev : ∃ w ∈ p.reverse.support, P w := by
    rcases h with ⟨w, hw, hPw⟩
    exact ⟨w, by simpa [Walk.support_reverse] using hw, hPw⟩
  rcases walk_prefix_first_in P p.reverse hrev with ⟨w, q', hPw, hsup, hedg, hfirst, hpath⟩
  refine ⟨w, q'.reverse, hPw, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have := hsup z hz
    rwa [Walk.support_reverse, List.mem_reverse] at this
  · intro e he
    rw [Walk.edges_reverse, List.mem_reverse] at he
    have := hedg e he
    rwa [Walk.edges_reverse, List.mem_reverse] at this
  · intro z hz hzw
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hfirst z hz hzw
  · intro hp
    exact (hpath hp.reverse).reverse

/-- Shorten a path between `X` and `Y` so that it meets `X` only at its start
and `Y` only at its end. -/
lemma shorten_path_between [DecidableEq V] {X Y : Finset V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ (x' y' : V) (q : G.Walk x' y'),
      x' ∈ X ∧ y' ∈ Y ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ∈ X → z = x') ∧
      (∀ z ∈ q.support, z ∈ Y → z = y') := by
  rcases walk_suffix_last_in (· ∈ X) p ⟨x, p.start_mem_support, hx⟩ with
    ⟨x', q1, hx', hsup1, _, hlastX, hpath1⟩
  have hq1_path : q1.IsPath := hpath1 hp
  rcases walk_prefix_first_in (· ∈ Y) q1 ⟨y, q1.end_mem_support, hy⟩ with
    ⟨y', q2, hy', hsup2, _, hfirstY, hpath2⟩
  refine ⟨x', y', q2, hx', hy', hpath2 hq1_path,
    fun z hz => hsup1 z (hsup2 z hz), ?_, ?_⟩
  · intro z hz hzX
    by_contra hne
    exact hlastX z (hsup2 z hz) hne hzX
  · intro z hz hzY
    by_contra hne
    exact hfirstY z hz hne hzY

/-- If a path `q : a → w` avoids `S` strictly before `w` and traverses edge `s(u₀, v₀)`
with `u₀ ∈ S` and `v₀ ∉ S`, then there is a walk from `a` to `v₀` avoiding both `S`
and the edge `s(u₀, v₀)`. -/
lemma path_before_edge_to_last [DecidableEq V] {S : Finset V} {u₀ v₀ : V}
    (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∉ S) :
    ∀ {a w : V} (q : G.Walk a w),
      q.IsPath → (∀ z ∈ q.support, z ≠ w → z ∉ S) → s(u₀, v₀) ∈ q.edges →
      ∃ r : G.Walk a v₀, (∀ z ∈ r.support, z ∉ S) ∧ s(u₀, v₀) ∉ r.edges := by
  intro a w q
  induction q with
  | nil => intro _ _ he; simp at he
  | @cons a c w hadj q' ih =>
    intro hq hfirst he
    have hnd := hq.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    have haw : a ≠ w := fun h => hnd.1 (h ▸ q'.end_mem_support)
    have haS : a ∉ S := hfirst a (by simp) haw
    have hau0 : a ≠ u₀ := fun h => haS (h ▸ hu₀)
    by_cases heq : s(a, c) = s(u₀, v₀)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hau0
      · exact ⟨Walk.nil, by simp [hv₀], by simp⟩
    · have he' : s(u₀, v₀) ∈ q'.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at he
        exact he.resolve_left (Ne.symm heq)
      have hq' : q'.IsPath := (Walk.isPath_def q').mpr hnd.2
      have hfirst' : ∀ z ∈ q'.support, z ≠ w → z ∉ S :=
        fun z hz hzw => hfirst z (List.mem_cons_of_mem _ hz) hzw
      rcases ih hq' hfirst' he' with ⟨r', hr'S, hr'e⟩
      refine ⟨Walk.cons hadj r', ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact haS
        · exact hr'S z hz'
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm heq, hr'e⟩

/-- Lift a walk in `G` that does not use edges in `s` to `G.deleteEdges s`. -/
def walkLiftDeleteEdges {s : Set (Sym2 V)} {a b : V} (p : G.Walk a b)
    (h : ∀ e ∈ p.edges, e ∉ s) : (G.deleteEdges s).Walk a b :=
  match p with
  | .nil => .nil
  | @Walk.cons _ _ a c b hadj p' =>
    .cons (G.deleteEdges_adj.mpr ⟨hadj, h s(a, c) (by simp)⟩)
      (walkLiftDeleteEdges p' (fun e he => h e (by simp [he])))

lemma walkLiftDeleteEdges_support {s : Set (Sym2 V)} {a b : V} (p : G.Walk a b)
    (h : ∀ e ∈ p.edges, e ∉ s) :
    (walkLiftDeleteEdges p h).support = p.support := by
  induction p with
  | nil => rfl
  | cons hadj p' ih =>
    simp [walkLiftDeleteEdges, ih]

lemma support_mapLe {G' G : SimpleGraph V} (h : G' ≤ G) {a b : V} (p : G'.Walk a b) :
    (p.mapLe h).support = p.support := by
  induction p with
  | nil => rfl
  | cons hadj p' ih =>
    simp [Walk.mapLe, ih]

/-- If a walk uses edge `s(u, v)`, its prefix before the first traversal avoids `s(u, v)`
and ends at `u` or `v`. -/
lemma walk_prefix_before_edge [DecidableEq V] {u v a b : V} (p : G.Walk a b)
    (hmem : s(u, v) ∈ p.edges) :
    ∃ (w : V) (q : G.Walk a w),
      (w = u ∨ w = v) ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      s(u, v) ∉ q.edges := by
  induction p with
  | nil => simp at hmem
  | @cons a c b hadj p' ih =>
    by_cases he : s(a, c) = s(u, v)
    · have ha : a = u ∨ a = v := by
        rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      refine ⟨a, Walk.nil, ha, ?_, by simp⟩
      intro z hz; simp at hz; subst hz; simp
    · have hmem' : s(u, v) ∈ p'.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · exact absurd h1.symm he
        · exact h2
      rcases ih hmem' with ⟨w, q', hw, hsup, hne⟩
      refine ⟨w, Walk.cons hadj q', hw, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hsup z hz')
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm he, hne⟩

/-- Symmetric version: suffix after the last traversal of `s(u, v)` avoids `s(u, v)`
and starts at `u` or `v`. -/
lemma walk_suffix_after_edge [DecidableEq V] {u v a b : V} (p : G.Walk a b)
    (hmem : s(u, v) ∈ p.edges) :
    ∃ (w : V) (q : G.Walk w b),
      (w = u ∨ w = v) ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      s(u, v) ∉ q.edges := by
  have hmem' : s(u, v) ∈ p.reverse.edges := by
    rwa [Walk.edges_reverse, List.mem_reverse]
  rcases walk_prefix_before_edge p.reverse hmem' with ⟨w, q', hw, hsup, hne⟩
  refine ⟨w, q'.reverse, hw, ?_, ?_⟩
  · intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have := hsup z hz
    rwa [Walk.support_reverse, List.mem_reverse] at this
  · rwa [Walk.edges_reverse, List.mem_reverse]

end WalkHelpers

section CycleArcs

variable {V : Type*} {G : SimpleGraph V}

/-- Cyclic adjacency on a cycle `c`: vertex `i % L` is adjacent to `(i + 1) % L`. -/
lemma cycle_adj_mod {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (i : ℕ) :
    G.Adj (c.getVert (i % c.length)) (c.getVert ((i + 1) % c.length)) := by
  have hL : 0 < c.length := by have := isCycle_three_le_length hc; omega
  set r := i % c.length
  have hr : r < c.length := Nat.mod_lt i hL
  have hmod : (i + 1) % c.length = (r + 1) % c.length := by
    simp only [r, Nat.mod_add_mod]
  rw [hmod]
  by_cases hlast : r + 1 < c.length
  · rw [Nat.mod_eq_of_lt hlast]
    exact Walk.adj_getVert_succ c hr
  · have hreq : r + 1 = c.length := by omega
    rw [hreq, Nat.mod_self, Walk.getVert_zero]
    have hadj := Walk.adj_getVert_succ c hr
    rw [hreq, Walk.getVert_length] at hadj
    exact hadj

/-- Forward walk of length `k` along a cycle `c` starting from index `i % c.length`. -/
def cycleArc {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (i : ℕ) :
    (k : ℕ) → G.Walk (c.getVert (i % c.length)) (c.getVert ((i + k) % c.length))
  | 0 => Walk.nil
  | k + 1 =>
    Walk.cons (cycle_adj_mod hc i)
      ((cycleArc hc (i + 1) k).copy rfl (by ring_nf))

lemma cycleArc_length {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (i k : ℕ) :
    (cycleArc hc i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp [cycleArc, ih]

lemma cycleArc_support {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (i k : ℕ) :
    (cycleArc hc i k).support =
      (List.range (k + 1)).map (fun t => c.getVert ((i + t) % c.length)) := by
  induction k generalizing i with
  | zero => simp [cycleArc]
  | succ k ih =>
    simp only [cycleArc, Walk.support_cons, Walk.support_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    change c.getVert ((i + 1 + t) % c.length) = c.getVert ((i + (t + 1)) % c.length)
    congr 1; congr 1; omega

/-- Distinct indices `< c.length` yield distinct vertices on a cycle `c`. -/
lemma cycle_getVert_inj {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.getVert i = c.getVert j) : i = j := by
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have htail_get : ∀ {a b : V} (w : G.Walk a b) (k : ℕ) (hk : k < w.support.tail.length),
      w.support.tail[k] = w.getVert (k + 1) := by
    intro a b w
    cases w with
    | nil => intro k hk; simp at hk
    | cons hadj w' =>
      intro k hk
      simp only [Walk.support_cons, List.tail_cons] at hk ⊢
      have hkle : k ≤ w'.length := by have := Walk.length_support w'; omega
      rw [Walk.getVert_cons_succ, ← Walk.getVert_eq_support_getElem w' hkle]
  have htail_len : c.support.tail.length = c.length := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons hadj p => simp [Walk.length_support]
  have hL : 0 < c.length := by have := isCycle_three_le_length hc; omega
  have idx_eq : ∀ {m : ℕ} (hm : m < c.length),
      c.support.tail[(m + c.length - 1) % c.length]'(by
        rw [htail_len]; exact Nat.mod_lt _ hL) = c.getVert m := by
    intro m hm
    rw [htail_get]
    by_cases hm0 : m = 0
    · subst hm0
      have : (0 + c.length - 1) % c.length = c.length - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel hL, Walk.getVert_length, Walk.getVert_zero]
    · have : (m + c.length - 1) % c.length = m - 1 := by
        have h1 : m + c.length - 1 = (m - 1) + c.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel (by omega)]
  have hnodup_get := List.nodup_iff_injective_getElem.mp hnd
  have hi' : (i + c.length - 1) % c.length < c.support.tail.length := by
    rw [htail_len]; exact Nat.mod_lt _ hL
  have hj' : (j + c.length - 1) % c.length < c.support.tail.length := by
    rw [htail_len]; exact Nat.mod_lt _ hL
  have hsame : c.support.tail[(i + c.length - 1) % c.length]'hi' =
      c.support.tail[(j + c.length - 1) % c.length]'hj' := by
    rw [idx_eq hi, idx_eq hj, heq]
  have hmod_eq : (i + c.length - 1) % c.length = (j + c.length - 1) % c.length := by
    have := @hnodup_get ⟨_, hi'⟩ ⟨_, hj'⟩ hsame
    exact congrArg Fin.val this
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · omega
  · subst hi0
    have h1 : (0 + c.length - 1) % c.length = c.length - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j + c.length - 1) % c.length = j - 1 := by
      have : j + c.length - 1 = (j - 1) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · subst hj0
    have h1 : (i + c.length - 1) % c.length = i - 1 := by
      have : i + c.length - 1 = (i - 1) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0 + c.length - 1) % c.length = c.length - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (i + c.length - 1) % c.length = i - 1 := by
      have : i + c.length - 1 = (i - 1) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (j + c.length - 1) % c.length = j - 1 := by
      have : j + c.length - 1 = (j - 1) + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

lemma cycle_exists_getVert_lt {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {x : V} (hx : x ∈ c.support) : ∃ i < c.length, c.getVert i = x := by
  rcases Walk.mem_support_iff_exists_getVert.mp hx with ⟨i, rfl, hi⟩
  by_cases hlt : i < c.length
  · exact ⟨i, hlt, rfl⟩
  · have hi_eq : i = c.length := by omega
    subst hi_eq
    have hL : 0 < c.length := by have := isCycle_three_le_length hc; omega
    exact ⟨0, hL, by rw [Walk.getVert_zero, Walk.getVert_length]⟩

lemma mod_add_cancel_lt {L r t1 t2 : ℕ} (hr : r < L) (ht1 : t1 < L) (ht2 : t2 < L)
    (h : (r + t1) % L = (r + t2) % L) : t1 = t2 := by
  have hsub : ∀ {x : ℕ}, L ≤ x → x < 2 * L → x % L = x - L := by
    intro x hge hlt
    have h1 : x = (x - L) + L := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases h1 : r + t1 < L <;> by_cases h2 : r + t2 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, hsub (by omega) (by omega)] at h; omega
  · rw [hsub (by omega) (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [hsub (by omega) (by omega), hsub (by omega) (by omega)] at h; omega

lemma cycleArc_isPath {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) {i k : ℕ}
    (hk : k < c.length) : (cycleArc hc i k).IsPath := by
  rw [Walk.isPath_def, cycleArc_support]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro t1 ht1 t2 ht2 heq
  rw [List.mem_range] at ht1 ht2
  have hL : 0 < c.length := by omega
  have hmod := cycle_getVert_inj hc (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) heq
  have h1 : (i % c.length + t1) % c.length = (i % c.length + t2) % c.length := by
    rw [Nat.mod_add_mod, hmod, ← Nat.mod_add_mod]
  exact mod_add_cancel_lt (Nat.mod_lt i hL) (by omega) (by omega) h1

lemma isPath_copy {a b a' b' : V} {p : G.Walk a b} (hp : p.IsPath)
    (ha : a = a') (hb : b = b') : (p.copy ha hb).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

lemma cycleArc_mem_support {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (i k : ℕ)
    {z : V} (hz : z ∈ (cycleArc hc i k).support) : z ∈ c.support := by
  rw [cycleArc_support, List.mem_map] at hz
  rcases hz with ⟨t, _, rfl⟩
  exact Walk.getVert_mem_support c _

/-- Given 3 distinct vertices `w₁, w₂, x` on a cycle `c`, split `c` into two paths between `w₁`
and `x` whose lengths sum to `c.length`, one of which avoids `w₂`. -/
lemma cycle_two_arcs_avoiding {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {w₁ w₂ x : V} (hw₁ : w₁ ∈ c.support) (hw₂ : w₂ ∈ c.support) (hx : x ∈ c.support)
    (h12 : w₁ ≠ w₂) (h1x : w₁ ≠ x) (h2x : w₂ ≠ x) :
    ∃ (p_avoid p_thru : G.Walk w₁ x),
      p_avoid.IsPath ∧ p_thru.IsPath ∧
      1 ≤ p_avoid.length ∧ 1 ≤ p_thru.length ∧
      p_avoid.length + p_thru.length = c.length ∧
      (∀ z ∈ p_avoid.support, z ∈ c.support) ∧
      (∀ z ∈ p_thru.support, z ∈ c.support) ∧
      w₂ ∉ p_avoid.support := by
  rcases cycle_exists_getVert_lt hc hw₁ with ⟨i, hi, rfl⟩
  rcases cycle_exists_getVert_lt hc hw₂ with ⟨m, hm, rfl⟩
  rcases cycle_exists_getVert_lt hc hx with ⟨j, hj, rfl⟩
  set L := c.length
  have hL : 3 ≤ L := isCycle_three_le_length hc
  have hij : i ≠ j := fun h => h1x (congrArg c.getVert h)
  have him : i ≠ m := fun h => h12 (congrArg c.getVert h)
  have hmj : m ≠ j := fun h => h2x (congrArg c.getVert h)
  set d₁ := (j + L - i) % L
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    by_cases hle : i ≤ j
    · have : j + L - i = (j - i) + L := by omega
      have hmod : d₁ = j - i := by
        dsimp [d₁]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hmod : d₁ = j + L - i := Nat.mod_eq_of_lt (by omega)
      omega
  have hd₁_lt : d₁ < L := Nat.mod_lt _ (by omega)
  set d₂ := L - d₁
  have hd₂_pos : 1 ≤ d₂ := by omega
  have hd₂_lt : d₂ < L := by omega
  have hi_mod : i % L = i := Nat.mod_eq_of_lt hi
  have hj_mod : j % L = j := Nat.mod_eq_of_lt hj
  have h_id1 : (i + d₁) % L = j := by
    by_cases hle : i ≤ j
    · have h1 : j + L - i = (j - i) + L := by omega
      have hd1_eq : d₁ = j - i := by
        dsimp [d₁]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd1_eq, Nat.add_sub_of_le hle, hj_mod]
    · have hd1_eq : d₁ = j + L - i := Nat.mod_eq_of_lt (by omega)
      rw [hd1_eq]
      have h2 : i + (j + L - i) = j + L := by omega
      rw [h2, Nat.add_mod_right, hj_mod]
  have h_jd2 : (j + d₂) % L = i := by
    have h1 : (j + d₂) % L = (i + d₁ + d₂) % L := by
      rw [← h_id1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i + d₁ + d₂ = i + L := by omega
    rw [h2, Nat.add_mod_right, hi_mod]
  let p1 : G.Walk (c.getVert i) (c.getVert j) :=
    (cycleArc hc i d₁).copy (by rw [hi_mod]) (by rw [h_id1])
  let p2 : G.Walk (c.getVert i) (c.getVert j) :=
    ((cycleArc hc j d₂).copy (by rw [hj_mod]) (by rw [h_jd2])).reverse
  have hp1_path : p1.IsPath := isPath_copy (cycleArc_isPath hc hd₁_lt) _ _
  have hp2_path : p2.IsPath := (isPath_copy (cycleArc_isPath hc hd₂_lt) _ _).reverse
  have hp1_len : p1.length = d₁ := by simp [p1, cycleArc_length]
  have hp2_len : p2.length = d₂ := by simp [p2, cycleArc_length]
  have hp1_sub : ∀ z ∈ p1.support, z ∈ c.support := by
    intro z hz; simp only [p1, Walk.support_copy] at hz; exact cycleArc_mem_support hc i d₁ hz
  have hp2_sub : ∀ z ∈ p2.support, z ∈ c.support := by
    intro z hz
    simp only [p2, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
    exact cycleArc_mem_support hc j d₂ hz
  by_cases hm1 : c.getVert m ∈ p1.support
  · have hm2 : c.getVert m ∉ p2.support := by
      intro hm2
      simp only [p1, Walk.support_copy, cycleArc_support, List.mem_map, List.mem_range] at hm1
      simp only [p2, Walk.support_reverse, List.mem_reverse, Walk.support_copy,
        cycleArc_support, List.mem_map, List.mem_range] at hm2
      rcases hm1 with ⟨t1, ht1, heq1⟩
      rcases hm2 with ⟨t2, ht2, heq2⟩
      have h1 := cycle_getVert_inj hc (Nat.mod_lt _ (by omega)) hm heq1
      have h2 := cycle_getVert_inj hc (Nat.mod_lt _ (by omega)) hm heq2
      have h12_eq : (i + t1) % L = (j + t2) % L := h1.trans h2.symm
      have ht1_ne0 : t1 ≠ 0 := by
        intro h0; subst h0; rw [add_zero, hi_mod] at h1; exact him h1
      have ht1_ned1 : t1 ≠ d₁ := by
        intro h0; subst h0; rw [h_id1] at h1; exact hmj h1.symm
      have ht2_ne0 : t2 ≠ 0 := by
        intro h0; subst h0; rw [add_zero, hj_mod] at h2; exact hmj h2.symm
      have ht2_ned2 : t2 ≠ d₂ := by
        intro h0; subst h0; rw [h_jd2] at h2; exact him h2
      have h3 : (i + t1) % L = (i + (d₁ + t2)) % L := by
        rw [h12_eq, ← h_id1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hdiff : t1 = d₁ + t2 := mod_add_cancel_lt hi (by omega) (by omega) h3
      omega
    exact ⟨p2, p1, hp2_path, hp1_path, by omega, by omega, by omega, hp2_sub, hp1_sub, hm2⟩
  · exact ⟨p1, p2, hp1_path, hp2_path, by omega, by omega, by omega, hp1_sub, hp2_sub, hm1⟩

/-- Given 3 distinct vertices `x₀, x₁, x₂` on a cycle `c`, split `c` into 3 arcs of lengths
`a01, a12, a20 ≥ 1` summing to `c.length`, and provide the 3 complementary paths of lengths
`c.length - a01`, `c.length - a12`, `c.length - a20`. -/
lemma cycle_three_complement_arcs {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    {x₀ x₁ x₂ : V}
    (hx₀ : x₀ ∈ c.support) (hx₁ : x₁ ∈ c.support) (hx₂ : x₂ ∈ c.support)
    (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h20 : x₂ ≠ x₀) :
    ∃ (a01 a12 a20 : ℕ)
      (p01 : G.Walk x₀ x₁) (p12 : G.Walk x₁ x₂) (p20 : G.Walk x₂ x₀),
      1 ≤ a01 ∧ 1 ≤ a12 ∧ 1 ≤ a20 ∧ a01 + a12 + a20 = c.length ∧
      p01.IsPath ∧ p01.length = c.length - a01 ∧ (∀ z ∈ p01.support, z ∈ c.support) ∧
      p12.IsPath ∧ p12.length = c.length - a12 ∧ (∀ z ∈ p12.support, z ∈ c.support) ∧
      p20.IsPath ∧ p20.length = c.length - a20 ∧ (∀ z ∈ p20.support, z ∈ c.support) := by
  rcases cycle_exists_getVert_lt hc hx₀ with ⟨i0, hi0, rfl⟩
  rcases cycle_exists_getVert_lt hc hx₁ with ⟨i1, hi1, rfl⟩
  rcases cycle_exists_getVert_lt hc hx₂ with ⟨i2, hi2, rfl⟩
  set L := c.length
  have hL : 3 ≤ L := isCycle_three_le_length hc
  have hne01 : i0 ≠ i1 := fun h => h01 (congrArg c.getVert h)
  have hne12 : i1 ≠ i2 := fun h => h12 (congrArg c.getVert h)
  have hne20 : i2 ≠ i0 := fun h => h20 (congrArg c.getVert h)
  have hi0_mod : i0 % L = i0 := Nat.mod_eq_of_lt hi0
  have hi1_mod : i1 % L = i1 := Nat.mod_eq_of_lt hi1
  have hi2_mod : i2 % L = i2 := Nat.mod_eq_of_lt hi2
  set u := (i1 + L - i0) % L
  set v := (i2 + L - i0) % L
  have hu_lt : u < L := Nat.mod_lt _ (by omega)
  have hv_lt : v < L := Nat.mod_lt _ (by omega)
  have h_i0u : (i0 + u) % L = i1 := by
    by_cases hle : i0 ≤ i1
    · have h1 : i1 + L - i0 = (i1 - i0) + L := by omega
      have hu_eq : u = i1 - i0 := by
        dsimp [u]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hu_eq, Nat.add_sub_of_le hle, hi1_mod]
    · have hu_eq : u = i1 + L - i0 := Nat.mod_eq_of_lt (by omega)
      rw [hu_eq]
      have : i0 + (i1 + L - i0) = i1 + L := by omega
      rw [this, Nat.add_mod_right, hi1_mod]
  have h_i0v : (i0 + v) % L = i2 := by
    by_cases hle : i0 ≤ i2
    · have h1 : i2 + L - i0 = (i2 - i0) + L := by omega
      have hv_eq : v = i2 - i0 := by
        dsimp [v]; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hv_eq, Nat.add_sub_of_le hle, hi2_mod]
    · have hv_eq : v = i2 + L - i0 := Nat.mod_eq_of_lt (by omega)
      rw [hv_eq]
      have : i0 + (i2 + L - i0) = i2 + L := by omega
      rw [this, Nat.add_mod_right, hi2_mod]
  have hu_pos : 1 ≤ u := by
    by_contra h; have hu0 : u = 0 := by omega
    rw [hu0, add_zero, hi0_mod] at h_i0u; exact hne01 h_i0u
  have hv_pos : 1 ≤ v := by
    by_contra h; have hv0 : v = 0 := by omega
    rw [hv0, add_zero, hi0_mod] at h_i0v; exact hne20 h_i0v.symm
  have huv : u ≠ v := by
    intro h; rw [h] at h_i0u; exact hne12 (h_i0u.symm.trans h_i0v)
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h1 : (i1 + (L - u)) % L = i0 := by
      have : (i1 + (L - u)) % L = (i0 + u + (L - u)) % L := by
        rw [← h_i0u, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have : i0 + u + (L - u) = i0 + L := by omega
      rw [this, Nat.add_mod_right, hi0_mod]
    have h2 : (i2 + (L - (v - u))) % L = i1 := by
      have : (i2 + (L - (v - u))) % L = (i0 + v + (L - (v - u))) % L := by
        rw [← h_i0v, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have : i0 + v + (L - (v - u)) = (i0 + u) + L := by omega
      rw [this, Nat.add_mod_right, h_i0u]
    refine ⟨u, v - u, L - v,
      ((cycleArc hc i1 (L - u)).copy (by rw [hi1_mod]) (by rw [h1])).reverse,
      ((cycleArc hc i2 (L - (v - u))).copy (by rw [hi2_mod]) (by rw [h2])).reverse,
      ((cycleArc hc i0 v).copy (by rw [hi0_mod]) (by rw [h_i0v])).reverse,
      by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (isPath_copy (cycleArc_isPath hc (by omega)) _ _).reverse
    · simp [cycleArc_length]
    · intro z hz; simp only [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz
    · exact (isPath_copy (cycleArc_isPath hc (by omega)) _ _).reverse
    · simp [cycleArc_length]
    · intro z hz; simp only [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz
    · exact (isPath_copy (cycleArc_isPath hc (by omega)) _ _).reverse
    · simp [cycleArc_length]; omega
    · intro z hz; simp only [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz
  · have h2 : (i1 + (L - (u - v))) % L = i2 := by
      have : (i1 + (L - (u - v))) % L = (i0 + u + (L - (u - v))) % L := by
        rw [← h_i0u, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have : i0 + u + (L - (u - v)) = (i0 + v) + L := by omega
      rw [this, Nat.add_mod_right, h_i0v]
    have h3 : (i2 + (L - v)) % L = i0 := by
      have : (i2 + (L - v)) % L = (i0 + v + (L - v)) % L := by
        rw [← h_i0v, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      have : i0 + v + (L - v) = i0 + L := by omega
      rw [this, Nat.add_mod_right, hi0_mod]
    refine ⟨L - u, u - v, v,
      (cycleArc hc i0 u).copy (by rw [hi0_mod]) (by rw [h_i0u]),
      (cycleArc hc i1 (L - (u - v))).copy (by rw [hi1_mod]) (by rw [h2]),
      (cycleArc hc i2 (L - v)).copy (by rw [hi2_mod]) (by rw [h3]),
      by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isPath_copy (cycleArc_isPath hc (by omega)) _ _
    · simp [cycleArc_length]; omega
    · intro z hz; simp only [Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz
    · exact isPath_copy (cycleArc_isPath hc (by omega)) _ _
    · simp [cycleArc_length]
    · intro z hz; simp only [Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz
    · exact isPath_copy (cycleArc_isPath hc (by omega)) _ _
    · simp [cycleArc_length]
    · intro z hz; simp only [Walk.support_copy] at hz
      exact cycleArc_mem_support hc _ _ hz

end CycleArcs

section RegularityAndDegTwo

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A vertex-transitive graph is regular. -/
lemma degree_eq_of_isVertexTransitive (htrans : LovaszConjecture.IsVertexTransitive G)
    (u v : V) : G.degree u = G.degree v := by
  rcases htrans u v with ⟨φ, rfl⟩
  symm
  exact φ.degree_eq u

/-- A finite connected vertex-transitive graph with at least 3 vertices has uniform degree ≥ 2. -/
lemma two_le_degree (hconn : G.Connected) (htrans : LovaszConjecture.IsVertexTransitive G)
    (hcard : 3 ≤ Fintype.card V) (v : V) : 2 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  interval_cases hdeg : G.degree v
  · have hex : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have : Fintype.card V ≤ 1 := by
        have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => Finset.mem_singleton.mpr (hall x)
        calc Fintype.card V = Finset.univ.card := rfl
          _ ≤ ({v} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton v
      omega
    rcases hex with ⟨w, hwv⟩
    rcases (hconn v w).some with _ | ⟨hadj, _⟩
    · exact hwv rfl
    · have hmem : _ ∈ G.neighborFinset v := (G.mem_neighborFinset v _).mpr hadj
      have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  · have hpos : (G.neighborFinset v).card = 1 := hdeg
    rcases Finset.card_eq_one.mp hpos with ⟨u, hu⟩
    have huv : G.Adj v u := by
      have : u ∈ G.neighborFinset v := by rw [hu]; exact Finset.mem_singleton_self u
      exact (G.mem_neighborFinset v u).mp this
    have hdegu : G.degree u = 1 := by rw [degree_eq_of_isVertexTransitive G htrans u v, hdeg]
    have hnu : G.neighborFinset u = {v} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨(G.mem_neighborFinset u v).mpr huv.symm, ?_⟩
      intro x hx
      have hcard1 : (G.neighborFinset u).card = 1 := hdegu
      rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
      have hvy : v = y := Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset u v).mpr huv.symm)
      have hxy : x = y := Finset.mem_singleton.mp (hy ▸ hx)
      exact hxy.trans hvy.symm
    have hex : ∃ w : V, w ≠ v ∧ w ≠ u := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {v, u} := by
        intro x _
        by_cases hx : x = v
        · simp [hx]
        · simp [hall x hx]
      have : Fintype.card V ≤ 2 := by
        calc Fintype.card V = Finset.univ.card := rfl
          _ ≤ ({v, u} : Finset V).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
    rcases hex with ⟨w, hwv, hwu⟩
    have hstay : ∀ {a b : V} (p : G.Walk a b), (a = v ∨ a = u) → (b = v ∨ b = u) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a c b hadj p' ih =>
        intro ha
        apply ih
        rcases ha with hav | hau
        · have hc : c ∈ G.neighborFinset v := (G.mem_neighborFinset v c).mpr (hav ▸ hadj)
          rw [hu, Finset.mem_singleton] at hc
          exact Or.inr hc
        · have hc : c ∈ G.neighborFinset u := (G.mem_neighborFinset u c).mpr (hau ▸ hadj)
          rw [hnu, Finset.mem_singleton] at hc
          exact Or.inl hc
    rcases hstay (hconn v w).some (Or.inl rfl) with rfl | rfl
    · exact hwv rfl
    · exact hwu rfl

/-- Any finite graph with minimum degree ≥ 2 and at least one vertex has a cycle. -/
lemma exists_cycle_of_deg_ge_two (hne : Nonempty V) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter
    (fun k => ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, ?_⟩⟩
    exact ⟨Classical.arbitrary V, Classical.arbitrary V, Walk.nil, Walk.IsPath.nil, rfl⟩
  set L := S.max' hS_ne
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 with ⟨a, b, p, hp, hp_len⟩
  have hp_max : ∀ {x y : V} (q : G.Walk x y), q.IsPath → q.length ≤ L := by
    intro x y q hq
    have hq_lt : q.length < Fintype.card V := by
      have h1 : q.support.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hq.support_nodup]
        exact Finset.card_le_univ _
      have h2 := Walk.length_support q
      omega
    exact Finset.le_max' S q.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq_lt, ⟨x, y, q, hq, rfl⟩⟩)
  have hL_pos : 1 ≤ L := by
    have hda : 2 ≤ (G.neighborFinset a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg a
    rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card) with ⟨x, hx⟩
    have hadj : G.Adj a x := (G.mem_neighborFinset a x).mp hx
    have h1 : (Walk.cons hadj Walk.nil).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hadj]
    exact hp_max _ h1
  cases p with
  | nil => simp at hp_len; omega
  | @cons a a₁ b ha1 p' =>
    have hnbr_in : ∀ x, G.Adj a x → x ∈ (Walk.cons ha1 p').support := by
      intro x hax
      by_contra hxnot
      let q : G.Walk x b := Walk.cons hax.symm (Walk.cons ha1 p')
      have hq : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hxnot, hp.support_nodup⟩
      have hle := hp_max q hq
      have hqlen : q.length = (Walk.cons ha1 p').length + 1 := rfl
      omega
    have hex_x : ∃ x, G.Adj a x ∧ x ≠ a₁ := by
      have hcard_er : 1 ≤ ((G.neighborFinset a).erase a₁).card := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a a₁).mpr ha1),
          SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg a; omega
      rcases Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a).erase a₁).card) with ⟨x, hx⟩
      rw [Finset.mem_erase, G.mem_neighborFinset] at hx
      exact ⟨x, hx.2, hx.1⟩
    rcases hex_x with ⟨x, hax, hxa1⟩
    have hx_in : x ∈ p'.support := by
      have := hnbr_in x hax
      simp only [Walk.support_cons, List.mem_cons] at this
      exact this.resolve_left (G.ne_of_adj hax.symm)
    have hp'_path : p'.IsPath := (Walk.isPath_def p').mpr ((Walk.isPath_def _).mp hp).of_cons
    rcases walk_prefix_first_in (· = x) p' ⟨x, hx_in, rfl⟩ with
      ⟨w, q, hwx, hq_sub, _, _, hq_path⟩
    subst hwx
    have hq_isPath : q.IsPath := hq_path hp'_path
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    let p_arc : G.Walk a w := Walk.cons ha1 q
    have hp_arc_path : p_arc.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨fun ha => hnd.1 (hq_sub a ha), hq_isPath.support_nodup⟩
    have hq_len : 1 ≤ q.length := by
      cases q with
      | nil => exact absurd rfl hxa1.symm
      | cons _ _ => simp
    let q_edge : G.Walk w a := Walk.cons hax.symm Walk.nil
    have hqe_path : q_edge.IsPath := by
      rw [Walk.isPath_def]; simp [q_edge, G.ne_of_adj hax.symm]
    refine ⟨a, p_arc.append q_edge, isCycle_append_of_inter_eq (G.ne_of_adj hax)
      hp_arc_path hqe_path ?_ ?_⟩
    · simp only [p_arc, q_edge, Walk.length_cons, Walk.length_nil]; omega
    · intro v _ hvq
      simp only [q_edge, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hvq
      rcases hvq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- If every vertex has degree `2` in a finite connected graph on `n ≥ 3` vertices,
there is a cycle of length `n`. -/
lemma exists_hamiltonian_cycle_of_deg_two (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 2) (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = Fintype.card V := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let S : Finset ℕ := (Finset.range (Fintype.card V)).filter
    (fun k => ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k)
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨Classical.arbitrary V, Classical.arbitrary V, Walk.nil, Walk.IsPath.nil, rfl⟩
  set L := S.max' hS_ne
  have hL_mem : L ∈ S := Finset.max'_mem S hS_ne
  rcases (Finset.mem_filter.mp hL_mem).2 with ⟨a, b, p, hp, hp_len⟩
  have hp_max : ∀ {x y : V} (q : G.Walk x y), q.IsPath → q.length ≤ L := by
    intro x y q hq
    have hq_lt : q.length < Fintype.card V := by
      have h1 : q.support.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hq.support_nodup]
        exact Finset.card_le_univ _
      have h2 := Walk.length_support q
      omega
    exact Finset.le_max' S q.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hq_lt, ⟨x, y, q, hq, rfl⟩⟩)
  have hL_pos : 1 ≤ L := by
    have hda : (G.neighborFinset a).card = 2 := hdeg a
    rcases Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card) with ⟨x, hx⟩
    have hadj : G.Adj a x := (G.mem_neighborFinset a x).mp hx
    have h1 : (Walk.cons hadj Walk.nil).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hadj]
    exact hp_max _ h1
  cases p with
  | nil => simp at hp_len; omega
  | @cons a a₁ b ha1 p' =>
    have hnbr_a_in : ∀ x, G.Adj a x → x ∈ (Walk.cons ha1 p').support := by
      intro x hax
      by_contra hxnot
      let q : G.Walk x b := Walk.cons hax.symm (Walk.cons ha1 p')
      have hq : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hxnot, hp.support_nodup⟩
      have hle := hp_max q hq
      have hqlen : q.length = (Walk.cons ha1 p').length + 1 := rfl
      omega
    have hex_x : ∃ x, G.Adj a x ∧ x ≠ a₁ := by
      have hcard_er : ((G.neighborFinset a).erase a₁).card = 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a a₁).mpr ha1),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg a]
      rcases Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a).erase a₁).card) with ⟨x, hx⟩
      rw [Finset.mem_erase, G.mem_neighborFinset] at hx
      exact ⟨x, hx.2, hx.1⟩
    rcases hex_x with ⟨x, hax, hxa1⟩
    have h_internal_two : ∀ {u v : V} (w : G.Walk u v) (prev : V) (hpu : G.Adj prev u),
        (Walk.cons hpu w).IsPath →
        ∀ z ∈ w.support, z ≠ v →
          ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂ ∧
            y₁ ∈ (Walk.cons hpu w).support ∧
            y₂ ∈ (Walk.cons hpu w).support ∧
            (z ≠ u → y₁ ≠ prev ∧ y₂ ≠ prev) := by
      intro u v w
      induction w with
      | nil =>
        intro prev _ _ z hz hzv
        simp at hz; exact absurd hz hzv
      | @cons u u' v huu' w' ih =>
        intro prev hpu hpath z hz hzv
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · refine ⟨prev, u', ?_, hpu.symm, huu', by simp, by simp, fun h => absurd rfl h⟩
          have hnd := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          exact fun heq => hnd.1.2 (heq ▸ w'.start_mem_support)
        · have hsubpath : (Walk.cons huu' w').IsPath := by
            rw [Walk.isPath_def]
            exact ((Walk.isPath_def _).mp hpath).of_cons
          rcases ih u huu' hsubpath z hz' hzv with ⟨y₁, y₂, h12, hzy1, hzy2, hy1, hy2, _⟩
          have hnd := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          have hprev_not : prev ∉ (Walk.cons huu' w').support := hnd.1
          have hy1_ne_prev : y₁ ≠ prev := fun h => hprev_not (h ▸ hy1)
          have hy2_ne_prev : y₂ ≠ prev := fun h => hprev_not (h ▸ hy2)
          exact ⟨y₁, y₂, h12, hzy1, hzy2, List.mem_cons_of_mem _ hy1,
            List.mem_cons_of_mem _ hy2, fun _ => ⟨hy1_ne_prev, hy2_ne_prev⟩⟩
    have hxb : x = b := by
      by_contra hxb
      have hx_in : x ∈ p'.support := by
        have := hnbr_a_in x hax
        simp only [Walk.support_cons, List.mem_cons] at this
        rcases this with rfl | hx'
        · exact absurd hax (G.loopless.irrefl x)
        · exact hx'
      rcases h_internal_two p' a ha1 hp x hx_in hxb with ⟨y₁, y₂, h12, hxy1, hxy2, _, _, hne_a⟩
      rcases hne_a hxa1 with ⟨hy1a, hy2a⟩
      have hsub : ({a, y₁, y₂} : Finset V) ⊆ G.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [G.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact hax.symm
        · exact hxy1
        · exact hxy2
      have hcard3 : ({a, y₁, y₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [Ne.symm hy1a, Ne.symm hy2a]
      have := Finset.card_le_card hsub
      rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree, hdeg x] at this
      omega
    subst x
    have hp'_pos : 1 ≤ p'.length := by
      cases p' with
      | nil => exact absurd rfl hxa1
      | cons _ _ => simp
    let p_full : G.Walk a b := Walk.cons ha1 p'
    let q_edge : G.Walk b a := Walk.cons hax.symm Walk.nil
    have hab : a ≠ b := G.ne_of_adj hax
    have hq_path : q_edge.IsPath := by
      rw [Walk.isPath_def]; simp [q_edge, hab.symm]
    have hc : (p_full.append q_edge).IsCycle := by
      refine isCycle_append_of_inter_eq hab hp hq_path ?_ ?_
      · simp [p_full, q_edge]; omega
      · intro v _ hvq
        simp only [q_edge, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hvq
        rcases hvq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    let U : Finset V := p_full.support.toFinset
    have hU_closed : ∀ z ∈ U, ∀ w, G.Adj z w → w ∈ U := by
      intro z hz w hzw
      have hz_sup : z ∈ p_full.support := List.mem_toFinset.mp hz
      have hsub_nbr : ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ G.Adj z y₁ ∧ G.Adj z y₂ ∧ y₁ ∈ U ∧ y₂ ∈ U := by
        by_cases hza : z = a
        · subst hza
          exact ⟨a₁, b, hxa1.symm, ha1, hax,
            List.mem_toFinset.mpr (by simp [p_full]),
            List.mem_toFinset.mpr (by simp [p_full, Walk.end_mem_support])⟩
        · have hz_p' : z ∈ p'.support := by
            simp only [p_full, Walk.support_cons, List.mem_cons] at hz_sup
            exact hz_sup.resolve_left hza
          by_cases hzb : z = b
          · subst z
            have hpred : ∃ prev ∈ p_full.support, G.Adj b prev ∧ prev ≠ a := by
              have hrev : p'.reverse.length = p'.length := Walk.length_reverse p'
              cases hpr : p'.reverse with
              | nil => rw [hpr] at hrev; simp at hrev; omega
              | @cons _ prev _ hbp q'' =>
                refine ⟨prev, ?_, hbp, ?_⟩
                · have : prev ∈ p'.reverse.support := by rw [hpr]; simp
                  rw [Walk.support_reverse, List.mem_reverse] at this
                  exact List.mem_cons_of_mem _ this
                · intro hpa
                  subst prev
                  have : a ∈ p'.reverse.support := by rw [hpr]; simp
                  rw [Walk.support_reverse, List.mem_reverse] at this
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1 this
            rcases hpred with ⟨prev, hprev_in, hbprev, hprev_ne⟩
            exact ⟨a, prev, hprev_ne.symm, hax.symm, hbprev,
              List.mem_toFinset.mpr (by simp [p_full]),
              List.mem_toFinset.mpr hprev_in⟩
          · rcases h_internal_two p' a ha1 hp z hz_p' hzb with ⟨y₁, y₂, h12, h1, h2, hy1, hy2, _⟩
            exact ⟨y₁, y₂, h12, h1, h2, List.mem_toFinset.mpr hy1, List.mem_toFinset.mpr hy2⟩
      rcases hsub_nbr with ⟨y₁, y₂, h12, h1, h2, hy1, hy2⟩
      have hsub2 : ({y₁, y₂} : Finset V) ⊆ G.neighborFinset z := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [G.mem_neighborFinset]
        rcases ht with rfl | rfl
        · exact h1
        · exact h2
      have hcard2 : (G.neighborFinset z).card ≤ ({y₁, y₂} : Finset V).card := by
        rw [Finset.card_pair h12]
        exact le_of_eq (hdeg z)
      have heq2 : ({y₁, y₂} : Finset V) = G.neighborFinset z :=
        Finset.eq_of_subset_of_card_le hsub2 hcard2
      have hw_mem : w ∈ ({y₁, y₂} : Finset V) := by
        rw [heq2, G.mem_neighborFinset]; exact hzw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact hy1
      · exact hy2
    have hU_univ : U = Finset.univ := by
      ext w
      simp only [Finset.mem_univ, iff_true]
      have hwalk_U : ∀ {u v : V} (q : G.Walk u v), u ∈ U → v ∈ U := by
        intro u v q
        induction q with
        | nil => exact id
        | cons hadj _ ih => intro hu; exact ih (hU_closed _ hu _ hadj)
      exact hwalk_U (hconn a w).some (List.mem_toFinset.mpr (by simp [p_full]))
    have hcard_U : p_full.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      change U.card = Fintype.card V
      rw [hU_univ, Finset.card_univ]
    refine ⟨a, p_full.append q_edge, hc, ?_⟩
    rw [Walk.length_append]
    have hlen_p : p_full.support.length = p_full.length + 1 := Walk.length_support p_full
    simp only [q_edge, Walk.length_cons, Walk.length_nil]
    omega

end RegularityAndDegTwo

section ThreeConnectedAtoms

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The open external neighborhood (boundary) of a vertex set `A`. -/
def bdry (A : Finset V) : Finset V :=
  Finset.univ.filter (fun v => v ∉ A ∧ ∃ a ∈ A, G.Adj a v)

/-- The exterior `(A ∪ bdry G A)ᶜ` of `A`. -/
def extSet (A : Finset V) : Finset V :=
  (A ∪ bdry G A)ᶜ

lemma mem_bdry {A : Finset V} {v : V} :
    v ∈ bdry G A ↔ v ∉ A ∧ ∃ a ∈ A, G.Adj a v := by
  simp [bdry]

lemma disjoint_bdry (A : Finset V) : Disjoint A (bdry G A) := by
  rw [Finset.disjoint_left]
  intro x hx hxb
  exact ((mem_bdry G).mp hxb).1 hx

lemma adj_mem_union_bdry {A : Finset V} {a b : V} (ha : a ∈ A) (hab : G.Adj a b) :
    b ∈ A ∪ bdry G A := by
  by_cases hb : b ∈ A
  · exact Finset.mem_union_left _ hb
  · exact Finset.mem_union_right _ ((mem_bdry G).mpr ⟨hb, a, ha, hab⟩)

lemma bdry_extSet_subset (A : Finset V) : bdry G (extSet G A) ⊆ bdry G A := by
  intro v hv
  rw [mem_bdry] at hv ⊢
  rcases hv with ⟨hv_not_ext, w, hw_ext, hwv⟩
  have hv_not_A : v ∉ A := by
    intro hvA
    have : w ∈ A ∪ bdry G A := adj_mem_union_bdry G hvA hwv.symm
    simp only [extSet, Finset.mem_compl] at hw_ext
    exact hw_ext this
  simp only [extSet, Finset.mem_compl, not_not, Finset.mem_union] at hv_not_ext
  rcases hv_not_ext with hvA | hvb
  · exact absurd hvA hv_not_A
  · exact (mem_bdry G).mp hvb

lemma bdry_subset_union_of_subset {X A : Finset V} (hXA : X ⊆ A) :
    X ∪ bdry G X ⊆ A ∪ bdry G A := by
  intro v hv
  simp only [Finset.mem_union] at hv ⊢
  rcases hv with hvX | hvb
  · exact Or.inl (hXA hvX)
  · rcases (mem_bdry G).mp hvb with ⟨_, a, ha, hav⟩
    exact Finset.mem_union.mp (adj_mem_union_bdry G (hXA ha) hav)

lemma extSet_subset_of_subset {X A : Finset V} (hXA : X ⊆ A) :
    extSet G A ⊆ extSet G X := by
  intro v hv
  simp only [extSet, Finset.mem_compl] at hv ⊢
  intro hmem
  exact hv (bdry_subset_union_of_subset G hXA hmem)

lemma bdry_map_iso (φ : G ≃g G) (A : Finset V) :
    bdry G (A.image φ) = (bdry G A).image φ := by
  ext y
  simp only [mem_bdry, Finset.mem_image]
  constructor
  · rintro ⟨hy_not, x, ⟨a, ha, rfl⟩, hxy⟩
    refine ⟨φ.symm y, ⟨?_, a, ha, ?_⟩, φ.apply_symm_apply y⟩
    · intro hmem
      exact hy_not ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩
    · have : G.Adj (φ a) (φ (φ.symm y)) := by rwa [φ.apply_symm_apply]
      exact (φ.map_rel_iff).mp this
  · rintro ⟨z, ⟨hz_not, a, ha, haz⟩, rfl⟩
    refine ⟨?_, φ a, ⟨a, ha, rfl⟩, (φ.map_rel_iff).mpr haz⟩
    rintro ⟨u, hu, hu_eq⟩
    exact hz_not (φ.injective hu_eq ▸ hu)

/-- A nonempty proper set with empty boundary contradicts connectedness. -/
lemma bdry_nonempty_of_connected (hconn : G.Connected) {A : Finset V}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : (bdry G A).Nonempty := by
  rcases hA with ⟨a, ha⟩
  rcases hAc with ⟨b, hb⟩
  rw [Finset.mem_compl] at hb
  have aux : ∀ {u v : V} (p : G.Walk u v), u ∈ A → v ∉ A → (bdry G A).Nonempty := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u c v huc p' ih =>
      intro hu hv
      by_cases hc : c ∈ A
      · exact ih hc hv
      · exact ⟨c, (mem_bdry G).mpr ⟨hc, u, hu, huc⟩⟩
  exact aux (hconn a b).some ha hb

/-- Submodularity of boundary cardinality for two sets `X` and `Y`. -/
lemma bdry_inter_card_add_extSet_inter_card_le (X Y : Finset V) :
    (bdry G (X ∩ Y)).card + (bdry G (extSet G X ∩ extSet G Y)).card ≤
      (bdry G X).card + (bdry G Y).card := by
  set SX := bdry G X
  set SY := bdry G Y
  set X' := extSet G X
  set Y' := extSet G Y
  have hsub1 : bdry G (X ∩ Y) ⊆ (X ∩ SY) ∪ (SX ∩ SY) ∪ (SX ∩ Y) := by
    intro z hz
    rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
    rw [Finset.mem_inter] at hw hz_not
    have hzX : z ∈ X ∪ SX := adj_mem_union_bdry G hw.1 hwz
    have hzY : z ∈ Y ∪ SY := adj_mem_union_bdry G hw.2 hwz
    simp only [Finset.mem_union, Finset.mem_inter] at hzX hzY ⊢
    rcases hzX with h1 | h1 <;> rcases hzY with h2 | h2
    · exact absurd ⟨h1, h2⟩ hz_not
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  have hsub2 : bdry G (X' ∩ Y') ⊆ (X' ∩ SY) ∪ (SX ∩ SY) ∪ (SX ∩ Y') := by
    intro z hz
    rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
    rw [Finset.mem_inter] at hw hz_not
    have hzX' : z ∈ X' ∪ SX := by
      have := adj_mem_union_bdry G hw.1 hwz
      simp only [Finset.mem_union] at this ⊢
      exact this.imp_right (fun h => bdry_extSet_subset G X h)
    have hzY' : z ∈ Y' ∪ SY := by
      have := adj_mem_union_bdry G hw.2 hwz
      simp only [Finset.mem_union] at this ⊢
      exact this.imp_right (fun h => bdry_extSet_subset G Y h)
    simp only [Finset.mem_union, Finset.mem_inter] at hzX' hzY' ⊢
    rcases hzX' with h1 | h1 <;> rcases hzY' with h2 | h2
    · exact absurd ⟨h1, h2⟩ hz_not
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  have hpartY : (X ∩ SY).card + (SX ∩ SY).card + (X' ∩ SY).card = SY.card := by
    have hd1 : Disjoint (X ∩ SY) (SX ∩ SY) :=
      (disjoint_bdry G X).mono Finset.inter_subset_left Finset.inter_subset_left
    have hd2 : Disjoint ((X ∩ SY) ∪ (SX ∩ SY)) (X' ∩ SY) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_inter] at hz1 hz2
      simp only [X', extSet, Finset.mem_compl, Finset.mem_union, not_or] at hz2
      rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact hz2.1.1 h
      · exact hz2.1.2 h
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, X', extSet, Finset.mem_compl, not_or]
    tauto
  have hpartX : (SX ∩ Y).card + (SX ∩ SY).card + (SX ∩ Y').card = SX.card := by
    have hd1 : Disjoint (SX ∩ Y) (SX ∩ SY) :=
      (disjoint_bdry G Y).mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((SX ∩ Y) ∪ (SX ∩ SY)) (SX ∩ Y') := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_inter] at hz1 hz2
      simp only [Y', extSet, Finset.mem_compl, Finset.mem_union, not_or] at hz2
      rcases hz1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hz2.2.1 h
      · exact hz2.2.2 h
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    congr 1
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Y', extSet, Finset.mem_compl, not_or]
    tauto
  have hc1 : (bdry G (X ∩ Y)).card ≤ (X ∩ SY).card + (SX ∩ SY).card + (SX ∩ Y).card :=
    calc (bdry G (X ∩ Y)).card
        ≤ ((X ∩ SY) ∪ (SX ∩ SY) ∪ (SX ∩ Y)).card := Finset.card_le_card hsub1
      _ ≤ ((X ∩ SY) ∪ (SX ∩ SY)).card + (SX ∩ Y).card := Finset.card_union_le _ _
      _ ≤ (X ∩ SY).card + (SX ∩ SY).card + (SX ∩ Y).card := by
          gcongr; exact Finset.card_union_le _ _
  have hc2 : (bdry G (X' ∩ Y')).card ≤ (X' ∩ SY).card + (SX ∩ SY).card + (SX ∩ Y').card :=
    calc (bdry G (X' ∩ Y')).card
        ≤ ((X' ∩ SY) ∪ (SX ∩ SY) ∪ (SX ∩ Y')).card := Finset.card_le_card hsub2
      _ ≤ ((X' ∩ SY) ∪ (SX ∩ SY)).card + (SX ∩ Y').card := Finset.card_union_le _ _
      _ ≤ (X' ∩ SY).card + (SX ∩ SY).card + (SX ∩ Y').card := by
          gcongr; exact Finset.card_union_le _ _
  omega

/-- Watkins (1970): A finite connected vertex-transitive graph with minimum degree ≥ 3
has no fragment with boundary size ≤ 2. -/
lemma no_small_fragment_of_deg_ge_three (hconn : G.Connected)
    (htrans : LovaszConjecture.IsVertexTransitive G)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v) :
    ∀ A : Finset V, A.Nonempty → (extSet G A).Nonempty → 3 ≤ (bdry G A).card := by
  by_contra h
  push Not at h
  let Frags : Finset (Finset V) :=
    Finset.univ.filter (fun A => A.Nonempty ∧ (extSet G A).Nonempty)
  have hFrags_ne : Frags.Nonempty := by
    rcases h with ⟨A₀, hA₀, hA₀', _⟩
    exact ⟨A₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀, hA₀'⟩⟩
  set κ := (Frags.image (fun A => (bdry G A).card)).min' (hFrags_ne.image _)
  have hκ_le : κ ≤ 2 := by
    rcases h with ⟨A₀, hA₀, hA₀', hcard⟩
    have hmem : (bdry G A₀).card ∈ Frags.image (fun A => (bdry G A).card) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀, hA₀'⟩)
    have := Finset.min'_le _ _ hmem
    omega
  have hκ_min : ∀ B : Finset V, B.Nonempty → (extSet G B).Nonempty → κ ≤ (bdry G B).card := by
    intro B hB hB'
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hB'⟩))
  let MinFrags : Finset (Finset V) := Frags.filter (fun A => (bdry G A).card = κ)
  have hMinFrags_ne : MinFrags.Nonempty := by
    have hmem := Finset.min'_mem (Frags.image (fun A => (bdry G A).card)) (hFrags_ne.image _)
    rcases Finset.mem_image.mp hmem with ⟨A, hA, hAκ⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hAκ⟩⟩
  set a := (MinFrags.image Finset.card).min' (hMinFrags_ne.image _)
  let IsAtom (B : Finset V) : Prop :=
    B.Nonempty ∧ (extSet G B).Nonempty ∧ (bdry G B).card = κ ∧ B.card = a
  have hex_atom : ∃ A : Finset V, IsAtom A := by
    have hmem := Finset.min'_mem (MinFrags.image Finset.card) (hMinFrags_ne.image _)
    rcases Finset.mem_image.mp hmem with ⟨A, hA, hAa⟩
    rw [Finset.mem_filter, Finset.mem_filter] at hA
    exact ⟨A, hA.1.2.1, hA.1.2.2, hA.2, hAa⟩
  have hAtom_min : ∀ B : Finset V, B.Nonempty → (extSet G B).Nonempty →
      (bdry G B).card = κ → a ≤ B.card := by
    intro B hB hB' hBκ
    have hBF : B ∈ MinFrags := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB, hB'⟩, hBκ⟩
    exact Finset.min'_le (MinFrags.image Finset.card) B.card (Finset.mem_image_of_mem Finset.card hBF)
  have hκ_pos : 1 ≤ κ := by
    rcases hex_atom with ⟨A, hA, hA', hAκ, _⟩
    have hAc : Aᶜ.Nonempty := by
      rcases hA' with ⟨w, hw⟩
      simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or] at hw
      exact ⟨w, Finset.mem_compl.mpr hw.1⟩
    have := Finset.card_pos.mpr (bdry_nonempty_of_connected G hconn hA hAc)
    omega
  have ha_ge2 : 2 ≤ a := by
    rcases hex_atom with ⟨A, hA, _, hAκ, hAa⟩
    have hpos : 1 ≤ a := by rw [← hAa]; exact Finset.card_pos.mpr hA
    by_contra hlt
    have ha1 : A.card = 1 := by omega
    rcases Finset.card_eq_one.mp ha1 with ⟨v, rfl⟩
    have hsub : G.neighborFinset v ⊆ bdry G {v} := by
      intro w hw
      rw [G.mem_neighborFinset] at hw
      rw [mem_bdry]
      exact ⟨by simp [G.ne_of_adj hw.symm], v, Finset.mem_singleton_self v, hw⟩
    have := Finset.card_le_card hsub
    have hdv := hdeg3 v
    change G.degree v ≤ (bdry G {v}).card at this
    omega
  have hproper : ∀ {A X : Finset V}, IsAtom A → X.Nonempty → X ⊂ A → κ + 1 ≤ (bdry G X).card := by
    intro A X ⟨_, hA', _, hAa⟩ hX hXA
    have hX' : (extSet G X).Nonempty := hA'.mono (extSet_subset_of_subset G hXA.subset)
    have hge : κ ≤ (bdry G X).card := hκ_min X hX hX'
    by_contra hlt
    have heq : (bdry G X).card = κ := by omega
    have hle := hAtom_min X hX hX' heq
    have hlt_card : X.card < A.card := Finset.card_lt_card hXA
    omega
  have hext_ge : ∀ {A : Finset V}, IsAtom A → a ≤ (extSet G A).card := by
    intro A ⟨hA, hA', hAκ, _⟩
    have hA'' : (extSet G (extSet G A)).Nonempty := by
      rcases hA with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or]
      refine ⟨?_, ?_⟩
      · simp [hx]
      · intro hxb
        have := bdry_extSet_subset G A hxb
        exact Finset.disjoint_left.mp (disjoint_bdry G A) hx this
    have hle : (bdry G (extSet G A)).card ≤ κ := by
      rw [← hAκ]; exact Finset.card_le_card (bdry_extSet_subset G A)
    have hge : κ ≤ (bdry G (extSet G A)).card := hκ_min _ hA' hA''
    exact hAtom_min _ hA' hA'' (by omega)
  have hatom_disj : ∀ {A B : Finset V}, IsAtom A → IsAtom B → A = B ∨ Disjoint A B := by
    intro A B hA hB
    by_cases hAB : A = B
    · exact Or.inl hAB
    · right
      by_contra hnot
      rw [Finset.not_disjoint_iff] at hnot
      have hinter_ne : (A ∩ B).Nonempty := by
        rcases hnot with ⟨x, hxA, hxB⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
      have hinter_ssub : A ∩ B ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
        intro heq
        have hsub : A ⊆ B := heq ▸ Finset.inter_subset_right
        exact hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hA.2.2.2, hB.2.2.2]))
      have hbdry_inter : κ + 1 ≤ (bdry G (A ∩ B)).card := hproper hA hinter_ne hinter_ssub
      by_cases hext_inter : (extSet G A ∩ extSet G B).Nonempty
      · have hext_ext : (extSet G (extSet G A ∩ extSet G B)).Nonempty := by
          rcases hA.1 with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          have hsub : extSet G A ∩ extSet G B ⊆ extSet G A := Finset.inter_subset_left
          have h1 : x ∈ extSet G (extSet G A) := by
            simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or]
            exact ⟨by simp [hx], fun hxb =>
              Finset.disjoint_left.mp (disjoint_bdry G A) hx (bdry_extSet_subset G A hxb)⟩
          exact extSet_subset_of_subset G hsub h1
        have hge2 : κ ≤ (bdry G (extSet G A ∩ extSet G B)).card := hκ_min _ hext_inter hext_ext
        have hsubmod := bdry_inter_card_add_extSet_inter_card_le G A B
        rw [hA.2.2.1, hB.2.2.1] at hsubmod
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hext_inter
        set SA := bdry G A
        set SB := bdry G B
        set A' := extSet G A
        set B' := extSet G B
        have hA'_card : A'.card = (A' ∩ B).card + (A' ∩ SB).card := by
          have hd : Disjoint (A' ∩ B) (A' ∩ SB) :=
            (disjoint_bdry G B).mono Finset.inter_subset_right Finset.inter_subset_right
          rw [← Finset.card_union_of_disjoint hd]
          congr 1
          ext z
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hz
            have hz_not_B' : z ∉ B' := fun h => by
              have : z ∈ A' ∩ B' := Finset.mem_inter.mpr ⟨hz, h⟩
              rw [hext_inter] at this
              exact Finset.notMem_empty z this
            simp only [B', extSet, Finset.mem_compl, not_not, Finset.mem_union] at hz_not_B'
            rcases hz_not_B' with h1 | h2
            · exact Or.inl ⟨hz, h1⟩
            · exact Or.inr ⟨hz, h2⟩
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        have hB_card : B.card = (A ∩ B).card + (SA ∩ B).card + (A' ∩ B).card := by
          have hd1 : Disjoint (A ∩ B) (SA ∩ B) :=
            (disjoint_bdry G A).mono Finset.inter_subset_left Finset.inter_subset_left
          have hd2 : Disjoint ((A ∩ B) ∪ (SA ∩ B)) (A' ∩ B) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [Finset.mem_union, Finset.mem_inter] at hz1 hz2
            simp only [A', extSet, Finset.mem_compl, Finset.mem_union, not_or] at hz2
            rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hz2.1.1 h
            · exact hz2.1.2 h
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
          congr 1
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, A', extSet, Finset.mem_compl, not_or]
          tauto
        have hSB_card : (A ∩ SB).card + (SA ∩ SB).card + (A' ∩ SB).card = κ := by
          rw [← hB.2.2.1]
          have hd1 : Disjoint (A ∩ SB) (SA ∩ SB) :=
            (disjoint_bdry G A).mono Finset.inter_subset_left Finset.inter_subset_left
          have hd2 : Disjoint ((A ∩ SB) ∪ (SA ∩ SB)) (A' ∩ SB) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [Finset.mem_union, Finset.mem_inter] at hz1 hz2
            simp only [A', extSet, Finset.mem_compl, Finset.mem_union, not_or] at hz2
            rcases hz1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hz2.1.1 h
            · exact hz2.1.2 h
          rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
          congr 1
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, A', extSet, Finset.mem_compl, not_or]
          tauto
        have hbdry_up : (bdry G (A ∩ B)).card ≤ (A ∩ SB).card + (SA ∩ SB).card + (SA ∩ B).card := by
          have hsub1 : bdry G (A ∩ B) ⊆ (A ∩ SB) ∪ (SA ∩ SB) ∪ (SA ∩ B) := by
            intro z hz
            rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
            rw [Finset.mem_inter] at hw hz_not
            have hzA : z ∈ A ∪ SA := adj_mem_union_bdry G hw.1 hwz
            have hzB : z ∈ B ∪ SB := adj_mem_union_bdry G hw.2 hwz
            simp only [Finset.mem_union, Finset.mem_inter] at hzA hzB ⊢
            rcases hzA with h1 | h1 <;> rcases hzB with h2 | h2
            · exact absurd ⟨h1, h2⟩ hz_not
            · exact Or.inl (Or.inl ⟨h1, h2⟩)
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl (Or.inr ⟨h1, h2⟩)
          calc (bdry G (A ∩ B)).card
              ≤ ((A ∩ SB) ∪ (SA ∩ SB) ∪ (SA ∩ B)).card := Finset.card_le_card hsub1
            _ ≤ ((A ∩ SB) ∪ (SA ∩ SB)).card + (SA ∩ B).card := Finset.card_union_le _ _
            _ ≤ (A ∩ SB).card + (SA ∩ SB).card + (SA ∩ B).card := by
                gcongr; exact Finset.card_union_le _ _
        have hA'_ge : B.card ≤ A'.card := by rw [hB.2.2.2]; exact hext_ge hA
        have hinter_pos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hinter_ne
        omega
  have hatom_cover : ∀ x : V, ∃ B : Finset V, IsAtom B ∧ x ∈ B := by
    rcases hex_atom with ⟨A, hA⟩
    rcases hA.1 with ⟨a₀, ha₀⟩
    intro x
    rcases htrans a₀ x with ⟨φ, hφ⟩
    refine ⟨A.image φ, ⟨?_, ?_, ?_, ?_⟩, Finset.mem_image.mpr ⟨a₀, ha₀, hφ⟩⟩
    · exact hA.1.image φ
    · rcases hA.2.1 with ⟨w, hw⟩
      refine ⟨φ w, ?_⟩
      simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or] at hw ⊢
      rw [bdry_map_iso]
      refine ⟨?_, ?_⟩
      · intro hm; rcases Finset.mem_image.mp hm with ⟨u, hu, hu_eq⟩
        exact hw.1 (φ.injective hu_eq ▸ hu)
      · intro hm; rcases Finset.mem_image.mp hm with ⟨u, hu, hu_eq⟩
        exact hw.2 (φ.injective hu_eq ▸ hu)
    · rw [bdry_map_iso, Finset.card_image_of_injective _ φ.injective, hA.2.2.1]
    · rw [Finset.card_image_of_injective _ φ.injective, hA.2.2.2]
  rcases hex_atom with ⟨A, hA⟩
  set SA := bdry G A
  have hSA_ne : SA.Nonempty := Finset.card_pos.mp (by rw [hA.2.2.1]; omega)
  rcases hSA_ne with ⟨x, hxSA⟩
  rcases hatom_cover x with ⟨B, hB, hxB⟩
  set SB := bdry G B
  have hAB_ne : A ≠ B := by
    intro heq; subst heq
    exact Finset.disjoint_left.mp (disjoint_bdry G A) hxB hxSA
  have hAB_disj : Disjoint A B := (hatom_disj hA hB).resolve_left hAB_ne
  rcases (mem_bdry G).mp hxSA with ⟨_, a₀, ha₀A, ha₀x⟩
  have ha₀SB : a₀ ∈ SB := (mem_bdry G).mpr
    ⟨Finset.disjoint_left.mp hAB_disj ha₀A, x, hxB, ha₀x.symm⟩
  by_cases hAB' : (A ∩ extSet G B).Nonempty
  · have hssub : A ∩ extSet G B ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
      intro heq
      have : a₀ ∈ A ∩ extSet G B := heq.symm ▸ ha₀A
      rw [Finset.mem_inter] at this
      simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or] at this
      exact this.2.2 ha₀SB
    have hbdry_ge : κ + 1 ≤ (bdry G (A ∩ extSet G B)).card := hproper hA hAB' hssub
    have hsub : bdry G (A ∩ extSet G B) ⊆ (A ∩ SB) ∪ (SA ∩ SB) ∪ (SA ∩ extSet G B) := by
      intro z hz
      rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
      rw [Finset.mem_inter] at hw hz_not
      have hzA : z ∈ A ∪ SA := adj_mem_union_bdry G hw.1 hwz
      have hzB' : z ∈ extSet G B ∪ SB := by
        have := adj_mem_union_bdry G hw.2 hwz
        simp only [Finset.mem_union] at this ⊢
        exact this.imp_right (fun h => bdry_extSet_subset G B h)
      simp only [Finset.mem_union, Finset.mem_inter] at hzA hzB' ⊢
      rcases hzA with h1 | h1 <;> rcases hzB' with h2 | h2
      · exact absurd ⟨h1, h2⟩ hz_not
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
    have hbdry_le : (bdry G (A ∩ extSet G B)).card ≤
        (A ∩ SB).card + (SA ∩ SB).card + (SA ∩ extSet G B).card :=
      calc (bdry G (A ∩ extSet G B)).card
          ≤ ((A ∩ SB) ∪ (SA ∩ SB) ∪ (SA ∩ extSet G B)).card := Finset.card_le_card hsub
        _ ≤ ((A ∩ SB) ∪ (SA ∩ SB)).card + (SA ∩ extSet G B).card := Finset.card_union_le _ _
        _ ≤ (A ∩ SB).card + (SA ∩ SB).card + (SA ∩ extSet G B).card := by
            gcongr; exact Finset.card_union_le _ _
    have hsum_SB : (A ∩ SB).card + (SA ∩ SB).card ≤ κ := by
      rw [← hB.2.2.1]
      have hd : Disjoint (A ∩ SB) (SA ∩ SB) :=
        (disjoint_bdry G A).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hsum_SA : (SA ∩ B).card + (SA ∩ SB).card + (SA ∩ extSet G B).card = κ := by
      rw [← hA.2.2.1]
      have hd1 : Disjoint (SA ∩ B) (SA ∩ SB) :=
        (disjoint_bdry G B).mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((SA ∩ B) ∪ (SA ∩ SB)) (SA ∩ extSet G B) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_union, Finset.mem_inter] at hz1 hz2
        simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or] at hz2
        rcases hz1 with ⟨_, h⟩ | ⟨_, h⟩
        · exact hz2.2.1 h
        · exact hz2.2.2 h
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, extSet, Finset.mem_compl, not_or]
      tauto
    have hSAB_pos : 1 ≤ (SA ∩ B).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxSA, hxB⟩⟩
    have hκ2 : κ = 2 := by omega
    have hASB_eq : (A ∩ SB).card = SB.card := by rw [hB.2.2.1]; omega
    have hSB_sub_A : SB ⊆ A := by
      have heq : A ∩ SB = SB :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hASB_eq.symm)
      exact heq ▸ Finset.inter_subset_left
    have hSAB_one : (SA ∩ B).card = 1 := by omega
    have hSAB_eq : SA ∩ B = {x} :=
      (Finset.card_eq_one.mp hSAB_one).elim fun y hy => by
        have hxy : x = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_inter.mpr ⟨hxSA, hxB⟩)
        rw [hy, hxy]
    have hBe_ne : (B.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxB, hB.2.2.2]
      omega
    have hBe_ssub : B.erase x ⊂ B := Finset.erase_ssubset hxB
    have hBe_ge : κ + 1 ≤ (bdry G (B.erase x)).card := hproper hB hBe_ne hBe_ssub
    have hBe_sub : bdry G (B.erase x) ⊆ {x} := by
      intro z hz
      rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
      rw [Finset.mem_erase] at hw
      have hzB : z ∈ B ∪ SB := adj_mem_union_bdry G hw.2 hwz
      rw [Finset.mem_union] at hzB
      rcases hzB with hzB | hzSB
      · rw [Finset.mem_singleton]
        by_contra hzx
        exact hz_not (Finset.mem_erase.mpr ⟨hzx, hzB⟩)
      · have hzA : z ∈ A := hSB_sub_A hzSB
        have hwSA : w ∈ SA := (mem_bdry G).mpr
          ⟨Finset.disjoint_right.mp hAB_disj hw.2, z, hzA, hwz.symm⟩
        have hw_in : w ∈ ({x} : Finset V) := hSAB_eq ▸ Finset.mem_inter.mpr ⟨hwSA, hw.2⟩
        exact absurd (Finset.mem_singleton.mp hw_in) hw.1
    have hBe_le : (bdry G (B.erase x)).card ≤ 1 := by
      calc (bdry G (B.erase x)).card ≤ ({x} : Finset V).card := Finset.card_le_card hBe_sub
        _ = 1 := Finset.card_singleton x
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAB'
    have hA_sub_SB : A ⊆ SB := by
      intro z hzA
      have hz_not_B : z ∉ B := Finset.disjoint_left.mp hAB_disj hzA
      have hz_not_B' : z ∉ extSet G B := fun h => by
        have : z ∈ A ∩ extSet G B := Finset.mem_inter.mpr ⟨hzA, h⟩
        rw [hAB'] at this
        exact Finset.notMem_empty z this
      simp only [extSet, Finset.mem_compl, not_not, Finset.mem_union] at hz_not_B'
      exact hz_not_B'.resolve_left hz_not_B
    have hle_a : a ≤ κ := by
      rw [← hA.2.2.2, ← hB.2.2.1]; exact Finset.card_le_card hA_sub_SB
    have ha2 : a = 2 := by omega
    have hκ2 : κ = 2 := by omega
    have hA_eq_SB : A = SB :=
      Finset.eq_of_subset_of_card_le hA_sub_SB (by rw [hA.2.2.2, hB.2.2.1]; omega)
    have hB_sub_SA : B ⊆ SA := by
      intro b hb
      have hsub_nbr : G.neighborFinset b ⊆ (B ∪ A).erase b := by
        intro w hw
        rw [G.mem_neighborFinset] at hw
        rw [Finset.mem_erase]
        refine ⟨G.ne_of_adj hw.symm, ?_⟩
        rw [hA_eq_SB]
        exact adj_mem_union_bdry G hb hw
      have hcard_er : ((B ∪ A).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hb),
          Finset.card_union_of_disjoint hAB_disj.symm, hB.2.2.2, hA.2.2.2, ha2]
      have heq_nbr : G.neighborFinset b = (B ∪ A).erase b :=
        Finset.eq_of_subset_of_card_le hsub_nbr (by
          rw [hcard_er]; exact hdeg3 b)
      have ha0_in : a₀ ∈ G.neighborFinset b := by
        rw [heq_nbr, Finset.mem_erase]
        exact ⟨fun h => Finset.disjoint_left.mp hAB_disj ha₀A (h ▸ hb),
          Finset.mem_union_right _ ha₀A⟩
      rw [mem_bdry]
      exact ⟨Finset.disjoint_right.mp hAB_disj hb, a₀, ha₀A,
        ((G.mem_neighborFinset b a₀).mp ha0_in).symm⟩
    have hB_eq_SA : B = SA :=
      Finset.eq_of_subset_of_card_le hB_sub_SA (by rw [hB.2.2.2, hA.2.2.1]; omega)
    have hAB_ne_empty : (A ∪ B).Nonempty := hA.1.mono Finset.subset_union_left
    have hAB_compl_ne : (A ∪ B)ᶜ.Nonempty := by
      rw [hB_eq_SA]; exact hA.2.1
    rcases bdry_nonempty_of_connected G hconn hAB_ne_empty hAB_compl_ne with ⟨z, hz⟩
    rcases (mem_bdry G).mp hz with ⟨hz_not, w, hw, hwz⟩
    rw [Finset.mem_union] at hw
    rcases hw with hwA | hwB
    · have : z ∈ A ∪ SA := adj_mem_union_bdry G hwA hwz
      rw [← hB_eq_SA] at this
      exact hz_not this
    · have : z ∈ B ∪ SB := adj_mem_union_bdry G hwB hwz
      rw [← hA_eq_SB, Finset.union_comm] at this
      exact hz_not this

/-- Consequence of `no_small_fragment_of_deg_ge_three`: 3-connectivity. -/
lemma three_connected_of_deg_ge_three (hconn : G.Connected)
    (htrans : LovaszConjecture.IsVertexTransitive G)
    (hdeg3 : ∀ v : V, 3 ≤ G.degree v)
    {S : Finset V} (hS : S.card ≤ 2) {u v : V} (hu : u ∉ S) (hv : v ∉ S) :
    ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S := by
  classical
  by_contra hno
  let A : Finset V := Finset.univ.filter (fun x => ∃ p : G.Walk u x, ∀ w ∈ p.support, w ∉ S)
  have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.nil, by simp [hu]⟩
  have hbdry_sub : bdry G A ⊆ S := by
    intro z hz
    rcases (mem_bdry G).mp hz with ⟨hzA, a, haA, haz⟩
    by_contra hzS
    rcases (Finset.mem_filter.mp haA).2 with ⟨p, hp⟩
    have hz_in : z ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.append (Walk.cons haz Walk.nil), ?_⟩
      intro w hw
      rw [Walk.support_append] at hw
      simp only [List.mem_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hw
      rcases hw with hw' | rfl
      · exact hp w hw'
      · exact hzS
    exact hzA hz_in
  have hv_ext : v ∈ extSet G A := by
    simp only [extSet, Finset.mem_compl, Finset.mem_union, not_or]
    refine ⟨?_, fun hvb => hv (hbdry_sub hvb)⟩
    intro hvA
    exact hno (Finset.mem_filter.mp hvA).2
  have h3 := no_small_fragment_of_deg_ge_three G hconn htrans hdeg3 A ⟨u, huA⟩ ⟨v, hv_ext⟩
  have hle : (bdry G A).card ≤ S.card := Finset.card_le_card hbdry_sub
  omega

end ThreeConnectedAtoms

section MengerTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` separates `X` from `Y` in `G` if every walk from `X` to `Y` visits `S`. -/
def Separates (G : SimpleGraph V) (X Y S : Finset V) : Prop :=
  ∀ {x y : V}, x ∈ X → y ∈ Y → ∀ p : G.Walk x y, ∃ w ∈ p.support, w ∈ S

/-- A family of `k` pairwise vertex-disjoint paths from `X` to `Y` in `G`. -/
structure DisjointPaths (G : SimpleGraph V) (X Y : Finset V) (k : ℕ) where
  src : Fin k → V
  dst : Fin k → V
  src_mem : ∀ i, src i ∈ X
  dst_mem : ∀ i, dst i ∈ Y
  walk : ∀ i, G.Walk (src i) (dst i)
  isPath : ∀ i, (walk i).IsPath
  disj : ∀ i j, i ≠ j → ∀ z, z ∈ (walk i).support → z ∉ (walk j).support

/-- Menger's theorem proved by strong induction on `G.edgeFinset.card` via edge deletion. -/
lemma menger_aux :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      ∀ (X Y : Finset V) (k : ℕ),
        (∀ S : Finset V, S.card < k → ¬ Separates G X Y S) →
        Nonempty (DisjointPaths G X Y k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm X Y k hnosep
    by_cases hempty : G.edgeFinset = ∅
    · have hsepXY : Separates G X Y (X ∩ Y) := by
        intro x y hx hy p
        cases p with
        | nil => exact ⟨x, by simp, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
        | cons hadj _ =>
          have hmem : s(x, _) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
          rw [hempty] at hmem
          exact absurd hmem (Finset.notMem_empty _)
      have hcard_ge : k ≤ (X ∩ Y).card := by
        by_contra hlt
        push Not at hlt
        exact hnosep (X ∩ Y) hlt hsepXY
      rcases Finset.exists_subset_card_eq hcard_ge with ⟨T, hTsub, hTcard⟩
      let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
      exact ⟨{
        src := fun i => (e i).val
        dst := fun i => (e i).val
        src_mem := fun i => (Finset.mem_inter.mp (hTsub (e i).property)).1
        dst_mem := fun i => (Finset.mem_inter.mp (hTsub (e i).property)).2
        walk := fun _ => Walk.nil
        isPath := fun _ => Walk.IsPath.nil
        disj := fun i j hij z hzi hzj => by
          simp only [Walk.support_nil, List.mem_singleton] at hzi hzj
          have heq : e i = e j := Subtype.ext (hzi.symm.trans hzj)
          exact hij (e.injective heq)
      }⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
      classical
      have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hcard_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro f hf
          rw [SimpleGraph.mem_edgeFinset] at hf ⊢
          exact SimpleGraph.edgeSet_mono hG'_le hf
        · intro heq
          have : s(u, v) ∈ G'.edgeFinset := heq ▸ he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
          exact this.2 ⟨Set.mem_singleton _, G.ne_of_adj huv⟩
      by_cases hsep' : ∃ S' : Finset V, S'.card < k ∧ Separates G' X Y S'
      · rcases hsep' with ⟨S', hS'card, hS'sep⟩
        have huS' : u ∉ S' := by
          intro huS'
          apply hnosep S' hS'card
          intro x y hx hy p
          by_cases hu_p : u ∈ p.support
          · exact ⟨u, hu_p, huS'⟩
          · have hno_e : ∀ f ∈ p.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq
              rw [Set.mem_singleton_iff] at hf_eq; subst hf_eq
              exact hu_p (Walk.fst_mem_support_of_mem_edges p hf)
            rcases hS'sep hx hy (walkLiftDeleteEdges p hno_e) with ⟨w, hw, hwS'⟩
            rw [walkLiftDeleteEdges_support] at hw
            exact ⟨w, hw, hwS'⟩
        have hvS' : v ∉ S' := by
          intro hvS'
          apply hnosep S' hS'card
          intro x y hx hy p
          by_cases hv_p : v ∈ p.support
          · exact ⟨v, hv_p, hvS'⟩
          · have hno_e : ∀ f ∈ p.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq
              rw [Set.mem_singleton_iff] at hf_eq; subst hf_eq
              exact hv_p (Walk.snd_mem_support_of_mem_edges p hf)
            rcases hS'sep hx hy (walkLiftDeleteEdges p hno_e) with ⟨w, hw, hwS'⟩
            rw [walkLiftDeleteEdges_support] at hw
            exact ⟨w, hw, hwS'⟩
        have hSu_sep : Separates G X Y (insert u S') := by
          intro x y hx hy p
          by_cases hu_p : u ∈ p.support
          · exact ⟨u, hu_p, Finset.mem_insert_self u S'⟩
          · have hno_e : ∀ f ∈ p.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq; rw [Set.mem_singleton_iff] at hf_eq; subst hf_eq
              exact hu_p (Walk.fst_mem_support_of_mem_edges p hf)
            rcases hS'sep hx hy (walkLiftDeleteEdges p hno_e) with ⟨w, hw, hwS'⟩
            rw [walkLiftDeleteEdges_support] at hw
            exact ⟨w, hw, Finset.mem_insert_of_mem hwS'⟩
        have hSv_sep : Separates G X Y (insert v S') := by
          intro x y hx hy p
          by_cases hv_p : v ∈ p.support
          · exact ⟨v, hv_p, Finset.mem_insert_self v S'⟩
          · have hno_e : ∀ f ∈ p.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq; rw [Set.mem_singleton_iff] at hf_eq; subst hf_eq
              exact hv_p (Walk.snd_mem_support_of_mem_edges p hf)
            rcases hS'sep hx hy (walkLiftDeleteEdges p hno_e) with ⟨w, hw, hwS'⟩
            rw [walkLiftDeleteEdges_support] at hw
            exact ⟨w, hw, Finset.mem_insert_of_mem hwS'⟩
        have hSu_card : (insert u S').card = k := by
          have hge : k ≤ (insert u S').card := by
            by_contra hlt; push Not at hlt; exact hnosep _ hlt hSu_sep
          rw [Finset.card_insert_of_notMem huS'] at hge ⊢
          omega
        have hSv_card : (insert v S').card = k := by
          rw [Finset.card_insert_of_notMem hvS']
          rw [Finset.card_insert_of_notMem huS'] at hSu_card
          exact hSu_card
        let L : Finset V := Finset.univ.filter
          (fun z => ∃ x ∈ X, ∃ q : G'.Walk x z, ∀ w ∈ q.support, w ∉ S')
        have hL_no_Y : ∀ z ∈ L, ∀ y ∈ Y, ∀ q : G'.Walk z y, ∃ w ∈ q.support, w ∈ S' := by
          intro z hzL y hy q
          by_contra hno
          push Not at hno
          rcases (Finset.mem_filter.mp hzL).2 with ⟨x, hx, q1, hq1⟩
          rcases hS'sep hx hy (q1.append q) with ⟨w, hw, hwS'⟩
          rw [Walk.support_append] at hw
          simp only [List.mem_append] at hw
          rcases hw with hw1 | hw2
          · exact hq1 w hw1 hwS'
          · exact hno w (List.mem_of_mem_tail hw2) hwS'
        have huv_L_xor : (u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L) := by
          have hnot_sep_G : ¬ Separates G X Y S' := hnosep S' hS'card
          unfold Separates at hnot_sep_G
          push Not at hnot_sep_G
          rcases hnot_sep_G with ⟨x, y, hx, hy, p, hp⟩
          have hmem_e : s(u, v) ∈ p.edges := by
            by_contra hno_e
            have hno' : ∀ f ∈ p.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq; rw [Set.mem_singleton_iff] at hf_eq; exact hno_e (hf_eq ▸ hf)
            rcases hS'sep hx hy (walkLiftDeleteEdges p hno') with ⟨w, hw, hwS'⟩
            rw [walkLiftDeleteEdges_support] at hw
            exact hp w hw hwS'
          rcases walk_prefix_before_edge p hmem_e with ⟨w1, q1, hw1, hq1_sub, hq1_noe⟩
          rcases walk_suffix_after_edge p hmem_e with ⟨w2, q2, hw2, hq2_sub, hq2_noe⟩
          have hq1_lift : ∃ q' : G'.Walk x w1, ∀ z ∈ q'.support, z ∉ S' := by
            have hno' : ∀ f ∈ q1.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq; rw [Set.mem_singleton_iff] at hf_eq; exact hq1_noe (hf_eq ▸ hf)
            refine ⟨walkLiftDeleteEdges q1 hno', fun z hz => ?_⟩
            rw [walkLiftDeleteEdges_support] at hz
            exact hp z (hq1_sub z hz)
          have hq2_lift : ∃ q' : G'.Walk w2 y, ∀ z ∈ q'.support, z ∉ S' := by
            have hno' : ∀ f ∈ q2.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq; rw [Set.mem_singleton_iff] at hf_eq; exact hq2_noe (hf_eq ▸ hf)
            refine ⟨walkLiftDeleteEdges q2 hno', fun z hz => ?_⟩
            rw [walkLiftDeleteEdges_support] at hz
            exact hp z (hq2_sub z hz)
          have hw1L : w1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hq1_lift⟩
          have hw2_notL : w2 ∉ L := by
            intro hw2L
            rcases hq2_lift with ⟨q', hq'⟩
            rcases hL_no_Y w2 hw2L y hy q' with ⟨z, hz, hzS'⟩
            exact hq' z hz hzS'
          rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact absurd hw1L hw2_notL
          · exact Or.inl ⟨hw1L, hw2_notL⟩
          · exact Or.inr ⟨hw1L, hw2_notL⟩
          · exact absurd hw1L hw2_notL
        -- Gluing step given orientation `u₀ ∈ L`, `v₀ ∉ L`, `G.Adj u₀ v₀`, `s(u₀, v₀) = s(u, v)`.
        have glue_oriented : ∀ (u₀ v₀ : V), G.Adj u₀ v₀ → s(u₀, v₀) = s(u, v) →
            u₀ ∉ S' → v₀ ∉ S' → u₀ ∈ L → v₀ ∉ L →
            (insert u₀ S').card = k → (insert v₀ S').card = k →
            Separates G X Y (insert u₀ S') → Separates G X Y (insert v₀ S') →
            Nonempty (DisjointPaths G X Y k) := by
          intro u₀ v₀ hadj0 he0 hu0S' hv0S' hu0L hv0L hSu0_card hSv0_card hSu0_sep hSv0_sep
          set Su := insert u₀ S'
          set Sv := insert v₀ S'
          have hu0_ne_v0 : u₀ ≠ v₀ := G.ne_of_adj hadj0
          have hv0_not_Su : v₀ ∉ Su := by
            simp [Su, hv0S', hu0_ne_v0.symm]
          have hu0_not_Sv : u₀ ∉ Sv := by
            simp [Sv, hu0S', hu0_ne_v0]
          -- 1. No `T` with `T.card < k` separates `X` from `Su` in `G'`.
          have hnosep_left : ∀ T : Finset V, T.card < k → ¬ Separates G' X Su T := by
            intro T hTcard hTsep
            apply hnosep T hTcard
            intro x y hx hy p
            let p_path := p.toPath
            rcases walk_prefix_first_in (· ∈ Su) p_path.val (hSu0_sep hx hy p_path.val) with
              ⟨w, q, hwSu, hq_sub, _, hq_first, hq_isPath⟩
            have hq_path : q.IsPath := hq_isPath p_path.property
            have hq_noe : ∀ f ∈ q.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq
              rw [Set.mem_singleton_iff, ← he0] at hf_eq
              subst hf_eq
              rcases path_before_edge_to_last (Finset.mem_insert_self u₀ S') hv0_not_Su
                q hq_path hq_first hf with ⟨r, hr_noSu, hr_noe⟩
              have hr_noe' : ∀ g ∈ r.edges, g ∉ ({s(u, v)} : Set (Sym2 V)) := by
                intro g hg hg_eq; rw [Set.mem_singleton_iff, ← he0] at hg_eq
                exact hr_noe (hg_eq ▸ hg)
              have hv0_in_L : v₀ ∈ L := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx,
                  walkLiftDeleteEdges r hr_noe', fun z hz => ?_⟩
                rw [walkLiftDeleteEdges_support] at hz
                exact fun hzS' => hr_noSu z hz (Finset.mem_insert_of_mem hzS')
              exact hv0L hv0_in_L
            rcases hTsep hx hwSu (walkLiftDeleteEdges q hq_noe) with ⟨t, ht, htT⟩
            rw [walkLiftDeleteEdges_support] at ht
            exact ⟨t, Walk.support_toPath_subset_support p (hq_sub t ht), htT⟩
          -- 2. No `T` with `T.card < k` separates `Sv` from `Y` in `G'`.
          have hnosep_right : ∀ T : Finset V, T.card < k → ¬ Separates G' Sv Y T := by
            intro T hTcard hTsep
            apply hnosep T hTcard
            intro x y hx hy p
            let p_rev := p.reverse.toPath
            have hhit : ∃ w ∈ p_rev.val.support, w ∈ Sv := by
              rcases hSv0_sep hx hy p_rev.val.reverse with ⟨w, hw, hwSv⟩
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact ⟨w, hw, hwSv⟩
            rcases walk_prefix_first_in (· ∈ Sv) p_rev.val hhit with
              ⟨w, q, hwSv, hq_sub, _, hq_first, hq_isPath⟩
            have hq_path : q.IsPath := hq_isPath p_rev.property
            have hq_noe : ∀ f ∈ q.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf hf_eq
              rw [Set.mem_singleton_iff, ← he0, Sym2.eq_swap] at hf_eq
              subst hf_eq
              rcases path_before_edge_to_last (Finset.mem_insert_self v₀ S') hu0_not_Sv
                q hq_path hq_first hf with ⟨r, hr_noSv, hr_noe⟩
              have hr_noe' : ∀ g ∈ r.reverse.edges, g ∉ ({s(u, v)} : Set (Sym2 V)) := by
                intro g hg hg_eq
                rw [Walk.edges_reverse, List.mem_reverse] at hg
                rw [Set.mem_singleton_iff, ← he0, Sym2.eq_swap] at hg_eq
                exact hr_noe (hg_eq ▸ hg)
              rcases hL_no_Y u₀ hu0L y hy (walkLiftDeleteEdges r.reverse hr_noe') with
                ⟨z, hz, hzS'⟩
              rw [walkLiftDeleteEdges_support, Walk.support_reverse, List.mem_reverse] at hz
              exact hr_noSv z hz (Finset.mem_insert_of_mem hzS')
            have hqrev_noe : ∀ f ∈ q.reverse.edges, f ∉ ({s(u, v)} : Set (Sym2 V)) := by
              intro f hf
              rw [Walk.edges_reverse, List.mem_reverse] at hf
              exact hq_noe f hf
            rcases hTsep hwSv hy (walkLiftDeleteEdges q.reverse hqrev_noe) with ⟨t, ht, htT⟩
            rw [walkLiftDeleteEdges_support, Walk.support_reverse, List.mem_reverse] at ht
            have ht_prev : t ∈ p.reverse.support := Walk.support_toPath_subset_support p.reverse (hq_sub t ht)
            rw [Walk.support_reverse, List.mem_reverse] at ht_prev
            exact ⟨t, ht_prev, htT⟩
          -- 3. Apply induction hypothesis on `G'` to `(X, Su)` and `(Sv, Y)`.
          rcases ih G'.edgeFinset.card hcard_lt G' rfl X Su k hnosep_left with ⟨dpL⟩
          rcases ih G'.edgeFinset.card hcard_lt G' rfl Sv Y k hnosep_right with ⟨dpR⟩
          -- Bijection `i ↦ dpL.dst i` from `Fin k` to `Su`, and `j ↦ dpR.src j` from `Fin k` to `Sv`.
          have hL_dst_inj : Function.Injective dpL.dst := by
            intro i₁ i₂ heq
            by_contra hne
            exact dpL.disj i₁ i₂ hne (dpL.dst i₁) (dpL.walk i₁).end_mem_support
              (by rw [heq]; exact (dpL.walk i₂).end_mem_support)
          have hR_src_inj : Function.Injective dpR.src := by
            intro j₁ j₂ heq
            by_contra hne
            exact dpR.disj j₁ j₂ hne (dpR.src j₁) (dpR.walk j₁).start_mem_support
              (by rw [heq]; exact (dpR.walk j₂).start_mem_support)
          have hL_dst_surj : ∀ z ∈ Su, ∃ i : Fin k, dpL.dst i = z := by
            have hcard_im : (Finset.univ.image dpL.dst).card = Su.card := by
              rw [Finset.card_image_of_injective _ hL_dst_inj, Finset.card_univ, Fintype.card_fin,
                hSu0_card]
            have heq_im : Finset.univ.image dpL.dst = Su :=
              Finset.eq_of_subset_of_card_le
                (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact dpL.dst_mem i)
                (le_of_eq hcard_im.symm)
            intro z hz
            rw [← heq_im] at hz
            rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩
            exact ⟨i, hi⟩
          have hR_src_surj : ∀ z ∈ Sv, ∃ j : Fin k, dpR.src j = z := by
            have hcard_im : (Finset.univ.image dpR.src).card = Sv.card := by
              rw [Finset.card_image_of_injective _ hR_src_inj, Finset.card_univ, Fintype.card_fin,
                hSv0_card]
            have heq_im : Finset.univ.image dpR.src = Sv :=
              Finset.eq_of_subset_of_card_le
                (fun z hz => by rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩; exact dpR.src_mem j)
                (le_of_eq hcard_im.symm)
            intro z hz
            rw [← heq_im] at hz
            rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩
            exact ⟨j, hj⟩
          -- Every vertex on `dpL.walk i` except `dpL.dst i` avoids `Su` and hence lies in `L`!
          have hL_vert_in_L : ∀ (i : Fin k) (z : V), z ∈ (dpL.walk i).support →
              z ≠ dpL.dst i → z ∈ L := by
            intro i z hz hzne
            have hno_Su : ∀ t ∈ (dpL.walk i).support, t ≠ dpL.dst i → t ∉ Su := by
              intro t ht htne htSu
              rcases hL_dst_surj t htSu with ⟨i', hi'⟩
              by_cases hii' : i = i'
              · subst hii'; exact htne hi'.symm
              · exact dpL.disj i i' hii' t ht (hi' ▸ (dpL.walk i').end_mem_support)
            let q := (dpL.walk i).takeUntil z hz
            let r := (dpL.walk i).dropUntil z hz
            have hdecomp : q.append r = dpL.walk i := Walk.take_spec (dpL.walk i) hz
            have hq_not_end : dpL.dst i ∉ q.support := by
              intro hmem_end
              have hnd := (dpL.isPath i).support_nodup
              rw [← hdecomp, Walk.support_append, List.nodup_append] at hnd
              cases hr : r with
              | nil => exact hzne rfl
              | cons hadj r'' =>
                have hb_tail : dpL.dst i ∈ r.support.tail := by
                  rw [hr]; simp only [Walk.support_cons, List.tail_cons]
                  exact r''.end_mem_support
                exact hnd.2.2 (dpL.dst i) hmem_end (dpL.dst i) hb_tail rfl
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, dpL.src i, dpL.src_mem i, q, ?_⟩
            intro t ht htS'
            have ht_in : t ∈ (dpL.walk i).support :=
              Walk.support_takeUntil_subset_support (dpL.walk i) hz ht
            have htne : t ≠ dpL.dst i := fun heq => hq_not_end (heq ▸ ht)
            exact hno_Su t ht_in htne (Finset.mem_insert_of_mem htS')
          -- Similarly, every vertex on `dpR.walk j` except `dpR.src j` avoids `Sv` AND avoids `L`!
          have hR_vert_not_L_S' : ∀ (j : Fin k) (z : V), z ∈ (dpR.walk j).support →
              z ≠ dpR.src j → z ∉ L ∧ z ∉ S' := by
            intro j z hz hzne
            have hno_Sv : ∀ t ∈ (dpR.walk j).support, t ≠ dpR.src j → t ∉ Sv := by
              intro t ht htne htSv
              rcases hR_src_surj t htSv with ⟨j', hj'⟩
              by_cases hjj' : j = j'
              · subst hjj'; exact htne hj'.symm
              · exact dpR.disj j j' hjj' t ht (hj' ▸ (dpR.walk j').start_mem_support)
            refine ⟨?_, fun hzS' => hno_Sv z hz hzne (Finset.mem_insert_of_mem hzS')⟩
            intro hzL
            let q := (dpR.walk j).takeUntil z hz
            let r := (dpR.walk j).dropUntil z hz
            have hdecomp : q.append r = dpR.walk j := Walk.take_spec (dpR.walk j) hz
            have hr_not_start : dpR.src j ∉ r.support := by
              intro hmem_st
              have hnd := (dpR.isPath j).support_nodup
              rw [← hdecomp, Walk.support_append, List.nodup_append] at hnd
              cases hr : r with
              | nil =>
                -- Wait: if `r = nil`, then `z = dpR.dst j`, and `dpR.src j ∈ r.support` means `dpR.src j = z`, contradicting `hzne`!
                rw [hr] at hmem_st; simp at hmem_st; exact hzne hmem_st.symm
              | cons hadj r'' =>
                simp only [hr, Walk.support_cons, List.mem_cons] at hmem_st
                rcases hmem_st with h1 | h2
                · exact hzne h1.symm
                · have hst_q : dpR.src j ∈ q.support := q.start_mem_support
                  have hst_tail : dpR.src j ∈ r.support.tail := by
                    rw [hr]; simp only [Walk.support_cons, List.tail_cons]; exact h2
                  exact hnd.2.2 (dpR.src j) hst_q (dpR.src j) hst_tail rfl
            rcases hL_no_Y z hzL (dpR.dst j) (dpR.dst_mem j) r with ⟨t, ht, htS'⟩
            have ht_in : t ∈ (dpR.walk j).support := Walk.support_dropUntil_subset_support (dpR.walk j) hz ht
            have htne : t ≠ dpR.src j := fun heq => hr_not_start (heq ▸ ht)
            exact hno_Sv t ht_in htne (Finset.mem_insert_of_mem htS')
          -- Match each `i : Fin k` to the unique `matchIdx i : Fin k` with
          -- `dpR.src (matchIdx i) = (if dpL.dst i = u₀ then v₀ else dpL.dst i)`.
          let target : Fin k → V := fun i => if dpL.dst i = u₀ then v₀ else dpL.dst i
          have htarget_mem : ∀ i : Fin k, target i ∈ Sv := by
            intro i
            dsimp [target]
            split_ifs with h
            · exact Finset.mem_insert_self v₀ S'
            · have hi := dpL.dst_mem i
              rw [Finset.mem_insert] at hi
              exact Finset.mem_insert_of_mem (hi.resolve_left h)
          let matchIdx : Fin k → Fin k := fun i => Classical.choose (hR_src_surj (target i) (htarget_mem i))
          have hmatch_spec : ∀ i : Fin k, dpR.src (matchIdx i) = target i :=
            fun i => Classical.choose_spec (hR_src_surj (target i) (htarget_mem i))
          have hmatch_inj : Function.Injective matchIdx := by
            intro i₁ i₂ heq
            have hteq : target i₁ = target i₂ := by
              rw [← hmatch_spec i₁, ← hmatch_spec i₂, heq]
            dsimp [target] at hteq
            split_ifs at hteq with h1 h2
            · exact hL_dst_inj (h1.trans h2.symm)
            · exfalso
              have hi2 := dpL.dst_mem i₂
              rw [Finset.mem_insert] at hi2
              exact hv0S' (hteq ▸ hi2.resolve_left h2)
            · exfalso
              have hi1 := dpL.dst_mem i₁
              rw [Finset.mem_insert] at hi1
              exact hv0S' (hteq.symm ▸ hi1.resolve_left h1)
            · exact hL_dst_inj hteq
          -- Build the glued walk `gluedWalk i : G.Walk (dpL.src i) (dpR.dst (matchIdx i))`.
          let gluedWalk (i : Fin k) : G.Walk (dpL.src i) (dpR.dst (matchIdx i)) :=
            if h : dpL.dst i = u₀ then
              have hsrc : dpR.src (matchIdx i) = v₀ := by rw [hmatch_spec i]; simp [target, h]
              ((dpL.walk i).mapLe hG'_le).append
                (Walk.cons (h ▸ hadj0) (((dpR.walk (matchIdx i)).mapLe hG'_le).copy hsrc rfl))
            else
              have hsrc : dpR.src (matchIdx i) = dpL.dst i := by rw [hmatch_spec i]; simp [target, h]
              ((dpL.walk i).mapLe hG'_le).append
                (((dpR.walk (matchIdx i)).mapLe hG'_le).copy hsrc rfl)
          have hglued_sup : ∀ (i : Fin k) (z : V), z ∈ (gluedWalk i).support ↔
              z ∈ (dpL.walk i).support ∨ z ∈ (dpR.walk (matchIdx i)).support := by
            intro i z
            dsimp [gluedWalk]
            split_ifs with h
            · rw [Walk.support_append, List.mem_append, support_mapLe]
              simp only [Walk.support_cons, List.tail_cons, Walk.support_copy, support_mapLe]
            · rw [Walk.support_append, List.mem_append, support_mapLe]
              constructor
              · rintro (h1 | h2)
                · exact Or.inl h1
                · right
                  have := List.mem_of_mem_tail h2
                  rwa [Walk.support_copy, support_mapLe] at this
              · rintro (h1 | h2)
                · exact Or.inl h1
                · by_cases hz : z = dpL.dst i
                  · subst hz; exact Or.inl (dpL.walk i).end_mem_support
                  · right
                    have hsrc : dpR.src (matchIdx i) = dpL.dst i := by
                      rw [hmatch_spec i]; simp [target, h]
                    have hcopy : z ∈ (((dpR.walk (matchIdx i)).mapLe hG'_le).copy hsrc rfl).support := by
                      rwa [Walk.support_copy, support_mapLe]
                    rw [← Walk.cons_tail_support, List.mem_cons] at hcopy
                    exact hcopy.resolve_left hz
          -- Helper: no vertex belongs to both `dpL.walk i` and `dpR.walk j` unless it equals
          -- `dpL.dst i = dpR.src j ∈ S'`.
          have hLR_inter : ∀ (i j : Fin k) (z : V),
              z ∈ (dpL.walk i).support → z ∈ (dpR.walk j).support →
              z = dpL.dst i ∧ z = dpR.src j ∧ z ∈ S' := by
            intro i j z hzL hzR
            have hz_in_L_or_S' : z ∈ L ∨ (z = dpL.dst i ∧ z ∈ S') := by
              by_cases heq : z = dpL.dst i
              · subst heq
                have hm := dpL.dst_mem i
                rw [Finset.mem_insert] at hm
                rcases hm with h1 | h2
                · exact Or.inl (h1 ▸ hu0L)
                · exact Or.inr ⟨rfl, h2⟩
              · exact Or.inl (hL_vert_in_L i z hzL heq)
            have hz_not_L : z ∉ L := by
              by_cases heq : z = dpR.src j
              · subst heq
                have hm := dpR.src_mem j
                rw [Finset.mem_insert] at hm
                rcases hm with h1 | h2
                · exact h1 ▸ hv0L
                · intro hLmem
                  rcases (Finset.mem_filter.mp hLmem).2 with ⟨_, _, q, hq⟩
                  exact hq _ q.end_mem_support h2
              · exact (hR_vert_not_L_S' j z hzR heq).1
            rcases hz_in_L_or_S' with hLmem | ⟨hzi, hzS'⟩
            · exact absurd hLmem hz_not_L
            · by_cases hzj : z = dpR.src j
              · exact ⟨hzi, hzj, hzS'⟩
              · exact absurd hzS' (hR_vert_not_L_S' j z hzR hzj).2
          -- Build `DisjointPaths G X Y k`.
          refine ⟨{
            src := dpL.src
            dst := fun i => dpR.dst (matchIdx i)
            src_mem := dpL.src_mem
            dst_mem := fun i => dpR.dst_mem (matchIdx i)
            walk := gluedWalk
            isPath := fun i => by
              dsimp [gluedWalk]
              split_ifs with h
              · have hsrc : dpR.src (matchIdx i) = v₀ := by rw [hmatch_spec i]; simp [target, h]
                have hLpath : ((dpL.walk i).mapLe hG'_le).IsPath := by
                  rw [Walk.isPath_def, support_mapLe]; exact (dpL.isPath i).support_nodup
                have hRpath : (Walk.cons (h ▸ hadj0) (((dpR.walk (matchIdx i)).mapLe hG'_le).copy hsrc rfl)).IsPath := by
                  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons, Walk.support_copy,
                    support_mapLe]
                  refine ⟨?_, (dpR.isPath (matchIdx i)).support_nodup⟩
                  intro hmem
                  rcases hLR_inter i (matchIdx i) (dpL.dst i) (dpL.walk i).end_mem_support hmem with
                    ⟨_, _, hS'⟩
                  exact hu0S' (h ▸ hS')
                refine isPath_append_of_inter_eq hLpath hRpath ?_
                intro z hz1 hz2
                rw [support_mapLe] at hz1
                simp only [Walk.support_cons, List.mem_cons, Walk.support_copy,
                  support_mapLe] at hz2
                rcases hz2 with rfl | hz2'
                · rfl
                · rcases hLR_inter i (matchIdx i) z hz1 hz2' with ⟨hzi, _, hS'⟩
                  exfalso; exact hu0S' (h ▸ hzi ▸ hS')
              · have hsrc : dpR.src (matchIdx i) = dpL.dst i := by rw [hmatch_spec i]; simp [target, h]
                have hLpath : ((dpL.walk i).mapLe hG'_le).IsPath := by
                  rw [Walk.isPath_def, support_mapLe]; exact (dpL.isPath i).support_nodup
                have hRpath : (((dpR.walk (matchIdx i)).mapLe hG'_le).copy hsrc rfl).IsPath := by
                  rw [Walk.isPath_def, Walk.support_copy, support_mapLe]
                  exact (dpR.isPath (matchIdx i)).support_nodup
                refine isPath_append_of_inter_eq hLpath hRpath ?_
                intro z hz1 hz2
                rw [support_mapLe] at hz1
                rw [Walk.support_copy, support_mapLe] at hz2
                exact (hLR_inter i (matchIdx i) z hz1 hz2).1
            disj := fun i₁ i₂ hne z hz1 hz2 => by
              rw [hglued_sup] at hz1 hz2
              rcases hz1 with h1L | h1R <;> rcases hz2 with h2L | h2R
              · exact dpL.disj i₁ i₂ hne z h1L h2L
              · rcases hLR_inter i₁ (matchIdx i₂) z h1L h2R with ⟨hz1', hz2', hzS'⟩
                have hne_u0 : dpL.dst i₂ ≠ u₀ := by
                  intro h2u0
                  have : dpR.src (matchIdx i₂) = v₀ := by rw [hmatch_spec i₂]; simp [target, h2u0]
                  rw [this] at hz2'
                  exact hv0S' (hz2' ▸ hzS')
                have hdst_eq : dpL.dst i₁ = dpL.dst i₂ := by
                  have hsrc : dpR.src (matchIdx i₂) = dpL.dst i₂ := by
                    rw [hmatch_spec i₂]; simp [target, hne_u0]
                  rw [← hz1', hz2', hsrc]
                exact hne (hL_dst_inj hdst_eq)
              · rcases hLR_inter i₂ (matchIdx i₁) z h2L h1R with ⟨hz2', hz1', hzS'⟩
                have hne_u0 : dpL.dst i₁ ≠ u₀ := by
                  intro h1u0
                  have : dpR.src (matchIdx i₁) = v₀ := by rw [hmatch_spec i₁]; simp [target, h1u0]
                  rw [this] at hz1'
                  exact hv0S' (hz1' ▸ hzS')
                have hdst_eq : dpL.dst i₂ = dpL.dst i₁ := by
                  have hsrc : dpR.src (matchIdx i₁) = dpL.dst i₁ := by
                    rw [hmatch_spec i₁]; simp [target, hne_u0]
                  rw [← hz2', hz1', hsrc]
                exact hne (hL_dst_inj hdst_eq.symm)
              · exact dpR.disj (matchIdx i₁) (matchIdx i₂) (fun h => hne (hmatch_inj h)) z h1R h2R
          }⟩
        rcases huv_L_xor with ⟨huL, hvL⟩ | ⟨hvL, huL⟩
        · exact glue_oriented u v huv rfl huS' hvS' huL hvL hSu_card hSv_card hSu_sep hSv_sep
        · exact glue_oriented v u huv.symm Sym2.eq_swap hvS' huS' hvL huL hSv_card hSu_card hSv_sep hSu_sep
      · push Not at hsep'
        rcases ih G'.edgeFinset.card hcard_lt G' rfl X Y k hsep' with ⟨dp⟩
        exact ⟨{
          src := dp.src
          dst := dp.dst
          src_mem := dp.src_mem
          dst_mem := dp.dst_mem
          walk := fun i => (dp.walk i).mapLe hG'_le
          isPath := fun i => by
            rw [Walk.isPath_def, support_mapLe]
            exact (dp.isPath i).support_nodup
          disj := fun i j hij z hzi hzj => by
            rw [support_mapLe] at hzi hzj
            exact dp.disj i j hij z hzi hzj
        }⟩

end MengerTheorem

section LongestCycleIntersection

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a 3-connected graph, any two cycles of maximum length share at least 3 vertices. -/
lemma three_le_card_inter_longest_cycles
    (h3conn : ∀ {S : Finset V}, S.card ≤ 2 → ∀ {u v : V}, u ∉ S → v ∉ S →
      ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S)
    {L : ℕ} (hmax : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L)
    {v₁ v₂ : V} {c₁ : G.Walk v₁ v₁} {c₂ : G.Walk v₂ v₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hL₁ : c₁.length = L) (hL₂ : c₂.length = L) :
    3 ≤ (c₁.support.toFinset ∩ c₂.support.toFinset).card := by
  set X := c₁.support.toFinset
  set Y := c₂.support.toFinset
  have hL3 : 3 ≤ L := hL₁ ▸ isCycle_three_le_length hc₁
  have hXcard : X.card = L := by rw [isCycle_support_toFinset_card hc₁, hL₁]
  have hYcard : Y.card = L := by rw [isCycle_support_toFinset_card hc₂, hL₂]
  by_contra hlt
  push Not at hlt
  -- Helper: cycle from 3 paths `A : w → x` (in X), `P : x → y` (internal disjoint from X ∪ Y),
  -- `B : w → y` (in Y), intersecting only at `w` between `A` and `B`.
  have cycle3_le : ∀ {w x y : V} (A : G.Walk w x) (P : G.Walk x y) (B : G.Walk w y),
      A.IsPath → P.IsPath → B.IsPath →
      1 ≤ P.length → w ≠ x → w ≠ y →
      (∀ z ∈ A.support, z ∈ B.support → z = w) →
      (∀ z ∈ P.support, z ∈ A.support → z = x) →
      (∀ z ∈ P.support, z ∈ B.support → z = y) →
      A.length + P.length + B.length ≤ L := by
    intro w x y A P B hA hP hB hPlen hwx hwy hAB hPA hPB
    have hAP : (A.append P).IsPath :=
      isPath_append_of_inter_eq hA hP (fun z hzA hzP => hPA z hzP hzA)
    have hcy : ((A.append P).append B.reverse).IsCycle := by
      refine isCycle_append_of_inter_eq hwy hAP hB.reverse ?_ ?_
      · rw [Walk.length_append, Walk.length_reverse]
        have hAlen : 1 ≤ A.length := by
          cases A with
          | nil => exact absurd rfl hwx
          | cons _ _ => simp
        have hBlen : 1 ≤ B.length := by
          cases B with
          | nil => exact absurd rfl hwy
          | cons _ _ => simp
        omega
      · intro z hzAP hzB
        rw [Walk.support_reverse, List.mem_reverse] at hzB
        rw [Walk.support_append, List.mem_append] at hzAP
        rcases hzAP with hzA | hzP
        · exact Or.inl (hAB z hzA hzB)
        · exact Or.inr (hPB z (List.mem_of_mem_tail hzP) hzB)
    have hle := hmax w _ hcy
    rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at hle
    exact hle
  -- Case split on `(X ∩ Y).card = 2`, `1`, or `0`.
  interval_cases hcard : (X ∩ Y).card
  · -- Case 0: `X ∩ Y = ∅`
    have hXY_disj : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hcard)
    have hnosep : ∀ S : Finset V, S.card < 3 → ¬ Separates G X Y S := by
      intro S hS hsep
      have hX_diff : (X \ S).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter X S
        have : (X ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hY_diff : (Y \ S).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter Y S
        have : (Y ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      rcases hX_diff with ⟨x, hx⟩; rw [Finset.mem_sdiff] at hx
      rcases hY_diff with ⟨y, hy⟩; rw [Finset.mem_sdiff] at hy
      rcases h3conn (by omega : S.card ≤ 2) hx.2 hy.2 with ⟨p, hp⟩
      rcases hsep hx.1 hy.1 p with ⟨w, hw, hwS⟩
      exact hp w hw hwS
    rcases menger_aux G.edgeFinset.card G rfl X Y 3 hnosep with ⟨dp⟩
    -- Shorten all 3 paths so they meet `X` and `Y` only at endpoints.
    have hsh : ∀ i : Fin 3, ∃ (x' y' : V) (q : G.Walk x' y'),
        x' ∈ X ∧ y' ∈ Y ∧ q.IsPath ∧
        (∀ z ∈ q.support, z ∈ (dp.walk i).support) ∧
        (∀ z ∈ q.support, z ∈ X → z = x') ∧
        (∀ z ∈ q.support, z ∈ Y → z = y') :=
      fun i => shorten_path_between (dp.walk i) (dp.isPath i) (dp.src_mem i) (dp.dst_mem i)
    rcases hsh 0 with ⟨x0, y0, P0, hx0, hy0, hP0, hP0_sub, hP0_X, hP0_Y⟩
    rcases hsh 1 with ⟨x1, y1, P1, hx1, hy1, hP1, hP1_sub, hP1_X, hP1_Y⟩
    rcases hsh 2 with ⟨x2, y2, P2, hx2, hy2, hP2, hP2_sub, hP2_X, hP2_Y⟩
    have h01_disj : ∀ z, z ∈ P0.support → z ∉ P1.support :=
      fun z h0 h1 => dp.disj 0 1 (by decide) z (hP0_sub z h0) (hP1_sub z h1)
    have h12_disj : ∀ z, z ∈ P1.support → z ∉ P2.support :=
      fun z h1 h2 => dp.disj 1 2 (by decide) z (hP1_sub z h1) (hP2_sub z h2)
    have h20_disj : ∀ z, z ∈ P2.support → z ∉ P0.support :=
      fun z h2 h0 => dp.disj 2 0 (by decide) z (hP2_sub z h2) (hP0_sub z h0)
    have hx01 : x0 ≠ x1 := fun h => h01_disj x0 P0.start_mem_support (h ▸ P1.start_mem_support)
    have hx12 : x1 ≠ x2 := fun h => h12_disj x1 P1.start_mem_support (h ▸ P2.start_mem_support)
    have hx20 : x2 ≠ x0 := fun h => h20_disj x2 P2.start_mem_support (h ▸ P0.start_mem_support)
    have hy01 : y0 ≠ y1 := fun h => h01_disj y0 P0.end_mem_support (h ▸ P1.end_mem_support)
    have hy12 : y1 ≠ y2 := fun h => h12_disj y1 P1.end_mem_support (h ▸ P2.end_mem_support)
    have hy20 : y2 ≠ y0 := fun h => h20_disj y2 P2.end_mem_support (h ▸ P0.end_mem_support)
    rcases cycle_three_complement_arcs hc₁
      (List.mem_toFinset.mp hx0) (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
      hx01 hx12 hx20 with
      ⟨a01, a12, a20, p01, p12, p20, ha01, ha12, ha20, hasum,
        hp01, hp01_len, hp01_sub, hp12, hp12_len, hp12_sub, hp20, hp20_len, hp20_sub⟩
    rcases cycle_three_complement_arcs hc₂
      (List.mem_toFinset.mp hy0) (List.mem_toFinset.mp hy1) (List.mem_toFinset.mp hy2)
      hy01 hy12 hy20 with
      ⟨b01, b12, b20, q01, q12, q20, hb01, hb12, hb20, hbsum,
        hq01, hq01_len, hq01_sub, hq12, hq12_len, hq12_sub, hq20, hq20_len, hq20_sub⟩
    -- Helper for 4-piece cycles when `Disjoint X Y`.
    have cycle4_le : ∀ {xa xb ya yb : V} (pA : G.Walk xa xb) (qB : G.Walk ya yb)
        (Pa : G.Walk xa ya) (Pb : G.Walk xb yb),
        pA.IsPath → qB.IsPath → Pa.IsPath → Pb.IsPath →
        xa ∈ X → xb ∈ X → ya ∈ Y → yb ∈ Y →
        (∀ z ∈ pA.support, z ∈ c₁.support) → (∀ z ∈ qB.support, z ∈ c₂.support) →
        (∀ z ∈ Pa.support, z ∈ X → z = xa) → (∀ z ∈ Pa.support, z ∈ Y → z = ya) →
        (∀ z ∈ Pb.support, z ∈ X → z = xb) → (∀ z ∈ Pb.support, z ∈ Y → z = yb) →
        (∀ z, z ∈ Pa.support → z ∉ Pb.support) →
        pA.length + Pb.length + qB.length + Pa.length ≤ L := by
      intro xa xb ya yb pA qB Pa Pb hpA hqB hPa hPb hxa hxb hya hyb
        hpA_sub hqB_sub hPaX hPaY hPbX hPbY hPdisj
      have hxa_ne_yb : xa ≠ yb := fun h => Finset.disjoint_left.mp hXY_disj hxa (h ▸ hyb)
      have hxb_ne_yb : xb ≠ yb := fun h => Finset.disjoint_left.mp hXY_disj hxb (h ▸ hyb)
      have hxa_ne_ya : xa ≠ ya := fun h => Finset.disjoint_left.mp hXY_disj hxa (h ▸ hya)
      have htop : (pA.append Pb).IsPath :=
        isPath_append_of_inter_eq hpA hPb (fun z hzA hzPb =>
          hPbX z hzPb (List.mem_toFinset.mpr (hpA_sub z hzA)))
      have hbot : (qB.reverse.append Pa.reverse).IsPath :=
        isPath_append_of_inter_eq hqB.reverse hPa.reverse (fun z hzB hzPa => by
          rw [Walk.support_reverse, List.mem_reverse] at hzB hzPa
          exact hPaY z hzPa (List.mem_toFinset.mpr (hqB_sub z hzB)))
      have hPalen : 1 ≤ Pa.length := by
        cases Pa with | nil => exact absurd rfl hxa_ne_ya | cons _ _ => simp
      have hPblen : 1 ≤ Pb.length := by
        cases Pb with | nil => exact absurd rfl hxb_ne_yb | cons _ _ => simp
      have hcy : ((pA.append Pb).append (qB.reverse.append Pa.reverse)).IsCycle := by
        refine isCycle_append_of_inter_eq hxa_ne_yb htop hbot ?_ ?_
        · simp only [Walk.length_append, Walk.length_reverse]
          have h1 : 1 ≤ pA.length := by
            cases pA with
            | nil => exact absurd Pa.start_mem_support (fun h => hPdisj _ h Pb.start_mem_support)
            | cons _ _ => simp
          omega
        · intro z hz1 hz2
          rw [Walk.support_append, List.mem_append] at hz1 hz2
          rcases hz1 with hzA | hzPb <;> rcases hz2 with hzB | hzPa
          · rw [Walk.support_reverse, List.mem_reverse] at hzB
            exact absurd (List.mem_toFinset.mpr (hqB_sub z hzB))
              (Finset.disjoint_left.mp hXY_disj (List.mem_toFinset.mpr (hpA_sub z hzA)))
          · have hzPa' : z ∈ Pa.support := by
              have := List.mem_of_mem_tail hzPa
              rwa [Walk.support_reverse, List.mem_reverse] at this
            exact Or.inl (hPaX z hzPa' (List.mem_toFinset.mpr (hpA_sub z hzA)))
          · rw [Walk.support_reverse, List.mem_reverse] at hzB
            exact Or.inr (hPbY z (List.mem_of_mem_tail hzPb) (List.mem_toFinset.mpr (hqB_sub z hzB)))
          · have hzPa' : z ∈ Pa.support := by
              have := List.mem_of_mem_tail hzPa
              rwa [Walk.support_reverse, List.mem_reverse] at this
            exact absurd (List.mem_of_mem_tail hzPb) (hPdisj z hzPa')
      have hle := hmax xa _ hcy
      simp only [Walk.length_append, Walk.length_reverse] at hle
      omega
    have hle01 := cycle4_le p01 q01 P0 P1 hp01 hq01 hP0 hP1 hx0 hx1 hy0 hy1
      hp01_sub hq01_sub hP0_X hP0_Y hP1_X hP1_Y h01_disj
    have hle12 := cycle4_le p12 q12 P1 P2 hp12 hq12 hP1 hP2 hx1 hx2 hy1 hy2
      hp12_sub hq12_sub hP1_X hP1_Y hP2_X hP2_Y h12_disj
    have hle20 := cycle4_le p20 q20 P2 P0 hp20 hq20 hP2 hP0 hx2 hx0 hy2 hy0
      hp20_sub hq20_sub hP2_X hP2_Y hP0_X hP0_Y h20_disj
    rw [hp01_len, hq01_len, hL₁, hL₂] at hle01
    rw [hp12_len, hq12_len, hL₁, hL₂] at hle12
    rw [hp20_len, hq20_len, hL₁, hL₂] at hle20
    rw [hL₁] at hasum; rw [hL₂] at hbsum
    omega
  · -- Case 1: `X ∩ Y = {w}`
    rcases Finset.card_eq_one.mp hcard with ⟨w, hw_eq⟩
    have hwX : w ∈ X := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
    have hwY : w ∈ Y := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
    have hXY_eq : ∀ z, z ∈ X → z ∈ Y → z = w := fun z hzX hzY =>
      Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_inter.mpr ⟨hzX, hzY⟩)
    have hnosep : ∀ S : Finset V, S.card < 3 → ¬ Separates G X Y S := by
      intro S hS hsep
      have hX_diff : (X \ S).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter X S
        have : (X ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hY_diff : (Y \ S).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter Y S
        have : (Y ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      rcases hX_diff with ⟨x, hx⟩; rw [Finset.mem_sdiff] at hx
      rcases hY_diff with ⟨y, hy⟩; rw [Finset.mem_sdiff] at hy
      rcases h3conn (by omega : S.card ≤ 2) hx.2 hy.2 with ⟨p, hp⟩
      rcases hsep hx.1 hy.1 p with ⟨u, hu, huS⟩
      exact hp u hu huS
    rcases menger_aux G.edgeFinset.card G rfl X Y 3 hnosep with ⟨dp⟩
    -- At least two of the 3 disjoint paths avoid `w`!
    have hex_two : ∃ i j : Fin 3, i ≠ j ∧ w ∉ (dp.walk i).support ∧ w ∉ (dp.walk j).support := by
      by_cases h0 : w ∈ (dp.walk 0).support
      · exact ⟨1, 2, by decide,
          dp.disj 0 1 (by decide) w h0, dp.disj 0 2 (by decide) w h0⟩
      · by_cases h1 : w ∈ (dp.walk 1).support
        · exact ⟨0, 2, by decide, h0, dp.disj 1 2 (by decide) w h1⟩
        · exact ⟨0, 1, by decide, h0, h1⟩
    rcases hex_two with ⟨i, j, hij, hwi, hwj⟩
    rcases shorten_path_between (dp.walk i) (dp.isPath i) (dp.src_mem i) (dp.dst_mem i) with
      ⟨x1, y1, P1, hx1, hy1, hP1, hP1_sub, hP1_X, hP1_Y⟩
    rcases shorten_path_between (dp.walk j) (dp.isPath j) (dp.src_mem j) (dp.dst_mem j) with
      ⟨x2, y2, P2, hx2, hy2, hP2, hP2_sub, hP2_X, hP2_Y⟩
    have hw_not_P1 : w ∉ P1.support := fun h => hwi (hP1_sub w h)
    have hw_not_P2 : w ∉ P2.support := fun h => hwj (hP2_sub w h)
    have hx1_ne_w : w ≠ x1 := fun h => hw_not_P1 (h ▸ P1.start_mem_support)
    have hx2_ne_w : w ≠ x2 := fun h => hw_not_P2 (h ▸ P2.start_mem_support)
    have hy1_ne_w : w ≠ y1 := fun h => hw_not_P1 (h ▸ P1.end_mem_support)
    have hy2_ne_w : w ≠ y2 := fun h => hw_not_P2 (h ▸ P2.end_mem_support)
    have hx12 : x1 ≠ x2 := fun h =>
      dp.disj i j hij x1 (hP1_sub x1 P1.start_mem_support) (h ▸ hP2_sub x2 P2.start_mem_support)
    have hy12 : y1 ≠ y2 := fun h =>
      dp.disj i j hij y1 (hP1_sub y1 P1.end_mem_support) (h ▸ hP2_sub y2 P2.end_mem_support)
    have hP1_len : 1 ≤ P1.length := by
      cases P1 with
      | nil => exact absurd (hXY_eq x1 hx1 hy1) hx1_ne_w.symm
      | cons _ _ => simp
    have hP2_len : 1 ≤ P2.length := by
      cases P2 with
      | nil => exact absurd (hXY_eq x2 hx2 hy2) hx2_ne_w.symm
      | cons _ _ => simp
    rcases cycle_three_complement_arcs hc₁
      (List.mem_toFinset.mp hwX) (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
      hx1_ne_w hx12 hx2_ne_w.symm with
      ⟨a01, a12, a20, p01, _, p20, ha01, ha12, ha20, hasum,
        hp01, hp01_len, hp01_sub, _, _, _, hp20, hp20_len, hp20_sub⟩
    rcases cycle_three_complement_arcs hc₂
      (List.mem_toFinset.mp hwY) (List.mem_toFinset.mp hy1) (List.mem_toFinset.mp hy2)
      hy1_ne_w hy12 hy2_ne_w.symm with
      ⟨b01, b12, b20, q01, _, q20, hb01, hb12, hb20, hbsum,
        hq01, hq01_len, hq01_sub, _, _, _, hq20, hq20_len, hq20_sub⟩
    have hle1 := cycle3_le p01 P1 q01 hp01 hP1 hq01 hP1_len hx1_ne_w hy1_ne_w
      (fun z hz1 hz2 => hXY_eq z (List.mem_toFinset.mpr (hp01_sub z hz1))
        (List.mem_toFinset.mpr (hq01_sub z hz2)))
      (fun z hzP hzA => hP1_X z hzP (List.mem_toFinset.mpr (hp01_sub z hzA)))
      (fun z hzP hzB => hP1_Y z hzP (List.mem_toFinset.mpr (hq01_sub z hzB)))
    have hle2 := cycle3_le p20.reverse P2 q20.reverse hp20.reverse hP2 hq20.reverse hP2_len
      hx2_ne_w hy2_ne_w
      (fun z hz1 hz2 => by
        rw [Walk.support_reverse, List.mem_reverse] at hz1 hz2
        exact hXY_eq z (List.mem_toFinset.mpr (hp20_sub z hz1))
          (List.mem_toFinset.mpr (hq20_sub z hz2)))
      (fun z hzP hzA => by
        rw [Walk.support_reverse, List.mem_reverse] at hzA
        exact hP2_X z hzP (List.mem_toFinset.mpr (hp20_sub z hzA)))
      (fun z hzP hzB => by
        rw [Walk.support_reverse, List.mem_reverse] at hzB
        exact hP2_Y z hzP (List.mem_toFinset.mpr (hq20_sub z hzB)))
    rw [hp01_len, hq01_len, hL₁, hL₂] at hle1
    rw [Walk.length_reverse, Walk.length_reverse, hp20_len, hq20_len, hL₁, hL₂] at hle2
    rw [hL₁] at hasum; rw [hL₂] at hbsum
    omega
  · -- Case 2: `X ∩ Y = {w₁, w₂}`
    rcases Finset.card_eq_two.mp hcard with ⟨w1, w2, hw12, hw_eq⟩
    have hw1X : w1 ∈ X := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self w1 {w2})).1
    have hw1Y : w1 ∈ Y := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self w1 {w2})).2
    have hw2X : w2 ∈ X := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
    have hw2Y : w2 ∈ Y := (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).2
    have hXY_eq : ∀ z, z ∈ X → z ∈ Y → z = w1 ∨ z = w2 := fun z hzX hzY => by
      have : z ∈ ({w1, w2} : Finset V) := hw_eq ▸ Finset.mem_inter.mpr ⟨hzX, hzY⟩
      simpa using this
    set S : Finset V := {w1, w2}
    have hS_card : S.card ≤ 2 := Finset.card_le_two
    have hX_diff : (X \ S).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter X S
      have : (X ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hY_diff : (Y \ S).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter Y S
      have : (Y ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rcases hX_diff with ⟨x₀, hx₀⟩; rw [Finset.mem_sdiff] at hx₀
    rcases hY_diff with ⟨y₀, hy₀⟩; rw [Finset.mem_sdiff] at hy₀
    rcases h3conn hS_card hx₀.2 hy₀.2 with ⟨p₀, hp₀⟩
    let p_path := p₀.toPath
    rcases shorten_path_between p_path.val p_path.property hx₀.1 hy₀.1 with
      ⟨x, y, P, hxX, hyY, hP, hP_sub, hP_X, hP_Y⟩
    have hP_noS : ∀ z ∈ P.support, z ∉ S := fun z hz =>
      hp₀ z (Walk.support_toPath_subset_support p₀ (hP_sub z hz))
    have hx_ne1 : w1 ≠ x := fun h => hP_noS x P.start_mem_support (by simp [S, h])
    have hx_ne2 : w2 ≠ x := fun h => hP_noS x P.start_mem_support (by simp [S, h])
    have hy_ne1 : w1 ≠ y := fun h => hP_noS y P.end_mem_support (by simp [S, h])
    have hy_ne2 : w2 ≠ y := fun h => hP_noS y P.end_mem_support (by simp [S, h])
    have hP_len : 1 ≤ P.length := by
      cases P with
      | nil =>
        rcases hXY_eq x hxX hyY with rfl | rfl
        · exact absurd rfl hx_ne1
        · exact absurd rfl hx_ne2
      | cons _ _ => simp
    rcases cycle_two_arcs_avoiding hc₁
      (List.mem_toFinset.mp hw1X) (List.mem_toFinset.mp hw2X) (List.mem_toFinset.mp hxX)
      hw12 hx_ne1 hx_ne2 with
      ⟨A_av, A_th, hAav, hAth, _, _, hAsum, hAav_sub, hAth_sub, hw2_not_Aav⟩
    rcases cycle_two_arcs_avoiding hc₂
      (List.mem_toFinset.mp hw1Y) (List.mem_toFinset.mp hw2Y) (List.mem_toFinset.mp hyY)
      hw12 hy_ne1 hy_ne2 with
      ⟨B_av, B_th, hBav, hBth, _, _, hBsum, hBav_sub, hBth_sub, hw2_not_Bav⟩
    have hle1 := cycle3_le A_th P B_av hAth hP hBav hP_len hx_ne1 hy_ne1
      (fun z hzA hzB => by
        rcases hXY_eq z (List.mem_toFinset.mpr (hAth_sub z hzA))
          (List.mem_toFinset.mpr (hBav_sub z hzB)) with rfl | rfl
        · rfl
        · exact absurd hzB hw2_not_Bav)
      (fun z hzP hzA => hP_X z hzP (List.mem_toFinset.mpr (hAth_sub z hzA)))
      (fun z hzP hzB => hP_Y z hzP (List.mem_toFinset.mpr (hBav_sub z hzB)))
    have hle2 := cycle3_le A_av P B_th hAav hP hBth hP_len hx_ne1 hy_ne1
      (fun z hzA hzB => by
        rcases hXY_eq z (List.mem_toFinset.mpr (hAav_sub z hzA))
          (List.mem_toFinset.mpr (hBth_sub z hzB)) with rfl | rfl
        · rfl
        · exact absurd hzA hw2_not_Aav)
      (fun z hzP hzA => hP_X z hzP (List.mem_toFinset.mpr (hAav_sub z hzA)))
      (fun z hzP hzB => hP_Y z hzP (List.mem_toFinset.mpr (hBth_sub z hzB)))
    rw [hL₁] at hAsum; rw [hL₂] at hBsum
    omega

end LongestCycleIntersection

section DoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Double counting `|C ∩ φ(C)|` over all automorphisms `φ : G ≃g G` gives `3 * |V| ≤ |C|^2`. -/
lemma three_mul_card_le_sq_of_inter_ge_three
    (htrans : LovaszConjecture.IsVertexTransitive G) (hne : Nonempty V)
    {C : Finset V} (hinter : ∀ φ : G ≃g G, 3 ≤ (C ∩ C.image φ).card) :
    3 * Fintype.card V ≤ C.card * C.card := by
  classical
  let _instAutFintype : Fintype (G ≃g G) :=
    Fintype.ofInjective (fun φ : G ≃g G => φ.toEquiv) (fun φ ψ h => RelIso.ext (Equiv.congr_fun h))
  -- For any `u, v₁, v₂`, the number of automorphisms sending `u` to `v₁` equals the number
  -- sending `u` to `v₂`.
  have hfiber_eq : ∀ u v₁ v₂ : V,
      (Finset.univ.filter (fun φ : G ≃g G => φ u = v₁)).card =
      (Finset.univ.filter (fun φ : G ≃g G => φ u = v₂)).card := by
    intro u v₁ v₂
    rcases htrans v₁ v₂ with ⟨ψ, hψ⟩
    refine Finset.card_bij (fun φ _ => φ.trans ψ) ?_ ?_ ?_
    · intro φ hφ
      rw [Finset.mem_filter] at hφ ⊢
      exact ⟨Finset.mem_univ _, by simp [hφ.2, hψ]⟩
    · intro φ₁ _ φ₂ _ heq
      ext x
      have := congrArg (fun f : G ≃g G => ψ.symm (f x)) heq
      simpa using this
    · intro φ hφ
      rw [Finset.mem_filter] at hφ
      refine ⟨φ.trans ψ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [hφ.2, ← hψ]
      · ext x; simp
  set v₀ := Classical.arbitrary V
  set k := (Finset.univ.filter (fun φ : G ≃g G => φ v₀ = v₀)).card
  have hfiber_mul : ∀ u v : V,
      Fintype.card V * (Finset.univ.filter (fun φ : G ≃g G => φ u = v)).card =
      Fintype.card (G ≃g G) := by
    intro u v
    have hsum : ∑ w : V, (Finset.univ.filter (fun φ : G ≃g G => φ u = w)).card =
        Fintype.card (G ≃g G) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext φ; simp
      · intro w₁ _ w₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro φ h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hconst : ∀ w : V, (Finset.univ.filter (fun φ : G ≃g G => φ u = w)).card =
        (Finset.univ.filter (fun φ : G ≃g G => φ u = v)).card :=
      fun w => hfiber_eq u w v
    simp only [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum
  have hfiber_val : ∀ u v : V,
      (Finset.univ.filter (fun φ : G ≃g G => φ u = v)).card = k := by
    intro u v
    have h1 := hfiber_mul u v
    have h2 := hfiber_mul v₀ v₀
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  -- Express `(C ∩ C.image φ).card` as a double indicator sum over `u, v ∈ C`.
  have hinter_sum : ∀ φ : G ≃g G,
      (C ∩ C.image φ).card = ∑ u ∈ C, ∑ v ∈ C, if φ u = v then 1 else 0 := by
    intro φ
    have h1 : (C ∩ C.image φ).card = (C.filter (fun u => φ u ∈ C)).card := by
      refine Finset.card_bij (fun y _ => φ.symm y) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_inter, Finset.mem_image] at hy
        rcases hy.2 with ⟨u, hu, rfl⟩
        rw [Finset.mem_filter]
        simpa using ⟨hu, hy.1⟩
      · intro y₁ _ y₂ _ heq
        exact φ.symm.injective heq
      · intro u hu
        rw [Finset.mem_filter] at hu
        exact ⟨φ u, Finset.mem_inter.mpr ⟨hu.2, Finset.mem_image_of_mem φ hu.1⟩, by simp⟩
    rw [h1, Finset.card_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp
  have hdouble : ∑ φ : G ≃g G, (C ∩ C.image φ).card = C.card * C.card * k := by
    simp only [hinter_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ u ∈ C, ∑ φ : G ≃g G, ∑ v ∈ C, (if φ u = v then 1 else 0) = C.card * k := by
      intro u _
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ C, ∑ φ : G ≃g G, (if φ u = v then 1 else 0) = k := by
        intro v _
        rw [← Finset.card_filter]
        exact hfiber_val u v
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hswap, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hlower : 3 * Fintype.card (G ≃g G) ≤ ∑ φ : G ≃g G, (C ∩ C.image φ).card := by
    calc 3 * Fintype.card (G ≃g G)
        = ∑ _φ : G ≃g G, 3 := by simp [mul_comm]
      _ ≤ ∑ φ : G ≃g G, (C ∩ C.image φ).card := Finset.sum_le_sum (fun φ _ => hinter φ)
  rw [hdouble] at hlower
  have hAut_pos : 0 < Fintype.card (G ≃g G) := Fintype.card_pos_iff.mpr ⟨Iso.refl⟩
  have hnk : Fintype.card V * k = Fintype.card (G ≃g G) := hfiber_mul v₀ v₀
  have hmul : 3 * Fintype.card V * Fintype.card (G ≃g G) ≤
      C.card * C.card * Fintype.card (G ≃g G) := by
    calc 3 * Fintype.card V * Fintype.card (G ≃g G)
        = Fintype.card V * (3 * Fintype.card (G ≃g G)) := by ring
      _ ≤ Fintype.card V * (C.card * C.card * k) := Nat.mul_le_mul_left _ hlower
      _ = C.card * C.card * (Fintype.card V * k) := by ring
      _ = C.card * C.card * Fintype.card (G ≃g G) := by rw [hnk]
  exact Nat.le_of_mul_le_mul_right hmul hAut_pos

end DoubleCounting

end BabaiLongCycles

open BabaiLongCycles

public theorem BabaiLongCycles.babai_proof
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (htrans : LovaszConjecture.IsVertexTransitive G)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      Real.sqrt (3 * Fintype.card V) ≤ (c.length : ℝ) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := two_le_degree G hconn htrans hcard
  set v₀ := Classical.arbitrary V
  by_cases hd2 : G.degree v₀ = 2
  · -- Case `d = 2`: `G` has a Hamiltonian cycle of length `n`, and `3n ≤ n^2` for `n ≥ 3`.
    have hall2 : ∀ v : V, G.degree v = 2 := fun v => by
      rw [degree_eq_of_isVertexTransitive G htrans v v₀, hd2]
    rcases exists_hamiltonian_cycle_of_deg_two G hconn hall2 hcard with ⟨v, c, hc, hlen⟩
    refine ⟨v, c, hc, ?_⟩
    rw [Real.sqrt_le_left (Nat.cast_nonneg _), hlen]
    have hnat : 3 * Fintype.card V ≤ Fintype.card V * Fintype.card V :=
      Nat.mul_le_mul_right (Fintype.card V) hcard
    have hreal : ((3 * Fintype.card V : ℕ) : ℝ) ≤ ((Fintype.card V * Fintype.card V : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith [sq (Fintype.card V : ℝ)]
  · -- Case `d ≥ 3`: `G` is 3-connected; any two longest cycles share ≥ 3 vertices.
    classical
    have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => by
      have h1 := hdeg2 v
      have h2 := degree_eq_of_isVertexTransitive G htrans v v₀
      omega
    have h3conn : ∀ {S : Finset V}, S.card ≤ 2 → ∀ {u v : V}, u ∉ S → v ∉ S →
        ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∉ S :=
      fun {_} hS {_ _} hu hv => three_connected_of_deg_ge_three G hconn htrans hdeg3 hS hu hv
    -- Existence of a maximum-length cycle.
    let CycLens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
      (fun k => ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k)
    have hCyc_ne : CycLens.Nonempty := by
      rcases exists_cycle_of_deg_ge_two G hne hdeg2 with ⟨v, c, hc⟩
      have hle : c.length ≤ Fintype.card V := by
        rw [← isCycle_support_toFinset_card hc]
        exact Finset.card_le_univ _
      exact ⟨c.length, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨v, c, hc, rfl⟩⟩⟩
    set L := CycLens.max' hCyc_ne
    rcases (Finset.mem_filter.mp (Finset.max'_mem CycLens hCyc_ne)).2 with ⟨v, c, hc, hL⟩
    have hmax : ∀ (u : V) (c' : G.Walk u u), c'.IsCycle → c'.length ≤ L := by
      intro u c' hc'
      have hle : c'.length ≤ Fintype.card V := by
        rw [← isCycle_support_toFinset_card hc']
        exact Finset.card_le_univ _
      exact Finset.le_max' CycLens c'.length (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ⟨u, c', hc', rfl⟩⟩)
    -- For every automorphism `φ : G ≃g G`, `c.map φ.toHom` is also a longest cycle.
    have hinter : ∀ φ : G ≃g G, 3 ≤ (c.support.toFinset ∩ c.support.toFinset.image φ).card := by
      intro φ
      let c' : G.Walk (φ v) (φ v) := c.map φ.toHom
      have hc' : c'.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [Walk.isTrail_def, Walk.edges_map]
          exact hc.isTrail.edges_nodup.map (Sym2.map.injective φ.injective)
        · intro hnil
          have : c'.length = 0 := by rw [hnil]; rfl
          rw [Walk.length_map] at this
          have := isCycle_three_le_length hc
          omega
        · rw [Walk.support_map, ← List.map_tail]
          exact hc.support_nodup.map φ.injective
      have hL' : c'.length = L := by rw [Walk.length_map, hL]
      have hsup' : c'.support.toFinset = c.support.toFinset.image φ := by
        ext x
        simp only [c', Walk.support_map, List.mem_toFinset, List.mem_map, Finset.mem_image]
        rfl
      rw [← hsup']
      exact three_le_card_inter_longest_cycles G (fun {_} hS {_ _} hu hv => h3conn hS hu hv)
        hmax hc hc' hL hL'
    have hnat : 3 * Fintype.card V ≤ c.support.toFinset.card * c.support.toFinset.card :=
      three_mul_card_le_sq_of_inter_ge_three G htrans hne hinter
    rw [isCycle_support_toFinset_card hc] at hnat
    refine ⟨v, c, hc, ?_⟩
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    have hreal : ((3 * Fintype.card V : ℕ) : ℝ) ≤ ((c.length * c.length : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith [sq (c.length : ℝ)]
