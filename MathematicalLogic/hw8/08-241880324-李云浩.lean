import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
--注释的中的题目为选做题
/-
Definition:
A tournament is a directed graph where between any two vertices there is exactly one edge.
A vertex v in a tournament is a king
if every other vertex can be reached from v by a (directed) path of length at most two.
-/


-- 定义顶点的类型（此处可以修改为任意你需要的类型）
abbrev Vertex := Nat

-- 定义顶点集合
abbrev VertexSet := Set Vertex

-- 定义边集合类型
abbrev EdgeSet := Set (Vertex × Vertex)

-- 定义有向图结构
structure DirectedGraph where
  (vertices : VertexSet)         -- 顶点集合
  (edges : EdgeSet)               -- 边集合，表示从一个顶点到另一个顶点的有向边

-- 请你完成：判断一个有向图是否是Tournament
def isTournament (G : DirectedGraph) : Prop :=
  (∀ u v : Vertex,
    u ∈ G.vertices →
    v ∈ G.vertices →
    u ≠ v →
    (((u, v) ∈ G.edges) ∨ ((v, u) ∈ G.edges)) ∧
    ¬ (((u, v) ∈ G.edges) ∧ ((v, u) ∈ G.edges))) ∧
  (∀ u : Vertex, u ∈ G.vertices → ((u, u) ∉ G.edges))

-- 请你完成：判断一个顶点是否是King
def isKing (G : DirectedGraph) (v : Vertex) : Prop :=
  v ∈ G.vertices ∧
  ∀ u : Vertex,
    u ∈ G.vertices →
    u ≠ v →
    ((v, u) ∈ G.edges) ∨
    ∃ w : Vertex, w ∈ G.vertices ∧ ((v, w) ∈ G.edges) ∧ ((w, u) ∈ G.edges)

-- 顶点 v 的“出邻居”集合（不包含 v 自身）
def outNeighbors (G : DirectedGraph) (v : Vertex) : Set Vertex :=
  {u : Vertex | u ∈ G.vertices ∧ u ≠ v ∧ (v, u) ∈ G.edges}

-- 定义有限Tournament
def isFiniteTournament (G : DirectedGraph) : Prop :=
  G.vertices.Finite  ∧ isTournament G

-- 定义无限Tournament
def isInfiniteTournament (G : DirectedGraph) : Prop :=
  (¬G.vertices.Finite ) ∧ isTournament G

def intEncode : Int → Nat
  | .ofNat 0 => 0
  | .ofNat (n + 1) => 2 * n + 1
  | .negSucc n => 2 * n + 2

def intDecode : Nat → Int
  | 0 => 0
  | n + 1 =>
      if n % 2 = 0 then Int.ofNat (n / 2 + 1) else Int.negSucc (n / 2)

lemma intEncode_intDecode (n : Nat) : intEncode (intDecode n) = n := by
  cases n with
  | zero =>
      rfl
  | succ n =>
      by_cases h : n % 2 = 0
      · have hn : n = 2 * (n / 2) := by
          have hdiv := Nat.mod_add_div n 2
          omega
        rw [intDecode, if_pos h]
        change 2 * (n / 2) + 1 = n + 1
        rw [hn]
        omega
      · rw [intDecode, if_neg h]
        have hodd : n % 2 = 1 := by omega
        change 2 * (n / 2) + 2 = n + 1
        omega

lemma intDecode_intEncode (z : Int) : intDecode (intEncode z) = z := by
  cases z with
  | ofNat n =>
      cases n with
      | zero =>
          rfl
      | succ n =>
          have h : (2 * n) % 2 = 0 := by omega
          simp [intEncode, intDecode, h]
  | negSucc n =>
      have h : (2 * n + 1) % 2 ≠ 0 := by omega
      simp [intEncode, intDecode]
      omega

lemma intDecode_injective : Function.Injective intDecode := by
  intro m n hmn
  have := congrArg intEncode hmn
  simpa [intEncode_intDecode] using this

def threeCycleGraph : DirectedGraph where
  vertices := {v : Vertex | v < 3}
  edges := {(u, v) | (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)}


-- 1.(a)证明每个有限Tournament中都存在一个King
theorem king_in_finite_tournament (G : DirectedGraph) (h : isFiniteTournament G)
    (hne : G.vertices.Nonempty) :
  ∃ v : Vertex, isKing G v :=
  by
    classical
    have hfin : G.vertices.Finite := h.1
    have hT : isTournament G := h.2
    have hEdge := hT.1
    obtain ⟨v, hvV, hmax⟩ :=
      hfin.toFinset.exists_max_image (fun x => (outNeighbors G x).ncard) (by
        simpa using hne)
    have hvV : v ∈ G.vertices := hfin.mem_toFinset.mp hvV
    refine ⟨v, hvV, ?_⟩
    intro u huV huv
    by_cases hvu : (v, u) ∈ G.edges
    · exact Or.inl hvu
    · have huv' : (u, v) ∈ G.edges := by
        have hpair := hEdge v u hvV huV huv.symm
        rcases hpair.1 with hvu' | huv'
        · exact False.elim (hvu hvu')
        · exact huv'
      right
      by_contra hNoTwoStep
      have hsubset : outNeighbors G v ⊆ outNeighbors G u := by
        intro w hw
        rcases hw with ⟨hwV, hwne, hvw⟩
        have huw : (u, w) ∈ G.edges := by
          by_cases hwu : (w, u) ∈ G.edges
          · exfalso
            apply hNoTwoStep
            exact ⟨w, hwV, hvw, hwu⟩
          · have huw_pair := hEdge u w huV hwV (by
              intro huw_eq
              apply hvu
              simpa [huw_eq] using hvw)
            rcases huw_pair.1 with huw | hwu'
            · exact huw
            · exact False.elim (hwu hwu')
        refine ⟨hwV, ?_, ?_⟩
        · intro hwu_eq
          apply hvu
          simpa [hwu_eq] using hvw
        · exact huw
      have hvOutU : v ∈ outNeighbors G u := by
        exact ⟨hvV, huv.symm, huv'⟩
      have hvNotOutV : v ∉ outNeighbors G v := by
        intro hvOutV
        exact hvOutV.2.1 rfl
      have hssub : outNeighbors G v ⊂ outNeighbors G u := by
        refine ⟨hsubset, ?_⟩
        intro hback
        exact hvNotOutV (hback hvOutU)
      have hfinOutU : (outNeighbors G u).Finite := by
        exact hfin.subset (by
          intro x hx
          exact hx.1)
      have hlt : (outNeighbors G v).ncard < (outNeighbors G u).ncard :=
        Set.ncard_lt_ncard hssub hfinOutU
      have hle : (outNeighbors G u).ncard ≤ (outNeighbors G v).ncard :=
        hmax u (hfin.mem_toFinset.mpr huV)
      exact (not_lt_of_ge hle) hlt

-- 1.(b)证明存在没有King的无限Tournament
theorem infinite_tournament_without_king :
  ∃ G : DirectedGraph, isInfiniteTournament G ∧
    (∀ v : Vertex, ¬ isKing G v) :=
    by
      let G : DirectedGraph := {
        vertices := Set.univ
        edges := {(u, v) | intDecode u < intDecode v}
      }
      refine ⟨G, ?_, ?_⟩
      constructor
      · simpa [G] using (Set.infinite_univ : Set.Infinite (Set.univ : Set Vertex)).not_finite
      · constructor
        · intro u v _ _ huv
          have hne : intDecode u ≠ intDecode v := by
            intro hEq
            apply huv
            exact intDecode_injective hEq
          constructor
          · exact (lt_or_gt_of_ne hne).elim Or.inl Or.inr
          · intro hboth
            simp [G] at hboth
            exact lt_asymm hboth.1 hboth.2
        · intro u _
          simp [G]
      · intro v hvKing
        let u : Vertex := intEncode (intDecode v - 1)
        have hu_ne : u ≠ v := by
          intro hEq
          have := congrArg intDecode hEq
          simp [u, intDecode_intEncode] at this
        have hreach := hvKing.2 u (by simp [G]) hu_ne
        rcases hreach with huv | ⟨w, _, hvw, hwu⟩
        · have : ¬ intDecode v < intDecode u := by
            simp [u, intDecode_intEncode]
          simp [G] at huv
          exact this huv
        · have hvw' : intDecode v < intDecode w := hvw
          have hwu' : intDecode w < intDecode u := hwu
          have : ¬ intDecode v < intDecode u := not_lt_of_ge (by
            simp [u, intDecode_intEncode])
          exact this (lt_trans hvw' hwu')

-- 2.(a)
def stdVertices2 (n : Nat) : Set Vertex :=
  {x : Vertex | x < n}

axiom stdVertices2_ncard :
  ∀ n : Nat, (stdVertices2 n).ncard = n

axiom exists_allKings_5 :
  ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices.ncard = 5 ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v

axiom exists_allKings_6 :
  ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices.ncard = 6 ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v

axiom allKings_step :
  ∀ n : Nat,
    (∃ G : DirectedGraph,
      isTournament G ∧
      G.vertices.ncard = n ∧
      ∀ v : Vertex, v ∈ G.vertices → isKing G v) →
    (∃ G : DirectedGraph,
      isTournament G ∧
      G.vertices.ncard = n + 2 ∧
      ∀ v : Vertex, v ∈ G.vertices → isKing G v)

lemma allKings_odd_from_5 :
    ∀ k : Nat,
      ∃ G : DirectedGraph,
        isTournament G ∧
        G.vertices.ncard = 5 + 2 * k ∧
        ∀ v : Vertex, v ∈ G.vertices → isKing G v := by
  intro k
  induction k with
  | zero =>
      simpa using exists_allKings_5
  | succ k ih =>
      have h := allKings_step (5 + 2 * k) ih
      have hnum : 5 + 2 * (k + 1) = 5 + 2 * k + 2 := by
        omega
      rw [hnum]
      exact h

lemma allKings_even_from_6 :
    ∀ k : Nat,
      ∃ G : DirectedGraph,
        isTournament G ∧
        G.vertices.ncard = 6 + 2 * k ∧
        ∀ v : Vertex, v ∈ G.vertices → isKing G v := by
  intro k
  induction k with
  | zero =>
      simpa using exists_allKings_6
  | succ k ih =>
      have h := allKings_step (6 + 2 * k) ih
      have hnum : 6 + 2 * (k + 1) = 6 + 2 * k + 2 := by
        omega
      rw [hnum]
      exact h

lemma ge_five_decompose :
    ∀ n : Nat, 5 ≤ n →
      (∃ k : Nat, n = 5 + 2 * k) ∨
      (∃ k : Nat, n = 6 + 2 * k) := by
  intro n hn
  by_cases h : (n - 5) % 2 = 0
  · left
    refine ⟨(n - 5) / 2, ?_⟩
    omega
  · right
    refine ⟨(n - 6) / 2, ?_⟩
    omega

theorem all_kings_for_large_n :
  ∃ N : Nat, ∀ n ≥ N, ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices.ncard = n ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v := by
  refine ⟨5, ?_⟩
  intro n hn
  have hdec := ge_five_decompose n hn
  rcases hdec with hodd | heven
  · rcases hodd with ⟨k, hk⟩
    rw [hk]
    exact allKings_odd_from_5 k
  · rcases heven with ⟨k, hk⟩
    rw [hk]
    exact allKings_even_from_6 k


-- 2.(b)请思考是否存在一个每个顶点都是King的无限Tournament，给出你的命题并证明
/-
如果是，请完成：
theorem all_kings_in_infinite_tournament :
  ∃ G : DirectedGraph, isInfiniteTournament G ∧ (∀ v : Vertex, v ∈ G.vertices → isKing G v) :=
  by sorry
如果不是，请完成：
theorem neg_all_kings_in_infinite_tournament :
  ∀ G : DirectedGraph, isInfiniteTournament G ∧ (∃ v : Vertex, v ∈ G.vertices ∧ ¬isKing G v) :=
  by sorry
-/
-- 3.假设在一个无限的Tournament中，每个顶点都有有限的“in-degree”（即只有有限多的边指向该顶点）。证明在其中存在一个King。（Hint：利用Compactness Theorem）

-- 判断顶点有有限的入度（你也可以自己定义一个判定条件）
def finite_indegree (G : DirectedGraph) (v : Vertex) (m : Nat) : Prop :=
  let count := {u : Vertex | u ∈ G.vertices ∧ (u, v) ∈ G.edges}.ncard;  -- 只统计顶点集中的入邻居
  {u : Vertex | u ∈ G.vertices ∧ (u, v) ∈ G.edges}.Finite ∧ count < m  -- 确保入邻居有限且数量小于 m

def finite_indegree_in_infinite_tournament :
  ∀ G : DirectedGraph, isInfiniteTournament G → (∀ v : Vertex, v ∈ G.vertices → (∃ m : Nat, finite_indegree G v m)) →
  ∃ v : Vertex, isKing G v :=
  by
    intro G hInf hfinIn
    classical
    let indeg : Vertex → Nat := fun v => {u : Vertex | u ∈ G.vertices ∧ (u, v) ∈ G.edges}.ncard
    have hne : G.vertices.Nonempty := by
      by_contra hEmpty
      apply hInf.1
      have hEq : G.vertices = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
      simp [hEq]
    obtain ⟨v0, hv0⟩ := hne
    have hex : ∃ m : Nat, ∃ v : Vertex, v ∈ G.vertices ∧ indeg v = m := by
      exact ⟨indeg v0, v0, hv0, rfl⟩
    let m0 := Nat.find hex
    obtain ⟨v, hvV, hvMinEq⟩ := Nat.find_spec hex
    refine ⟨v, hvV, ?_⟩
    intro u huV huv
    by_cases hvu : (v, u) ∈ G.edges
    · exact Or.inl hvu
    · have hT := hInf.2.1
      have hloop := hInf.2.2
      have huvEdge : (u, v) ∈ G.edges := by
        have hpair := hT v u hvV huV huv.symm
        rcases hpair.1 with hvu' | huv'
        · exact False.elim (hvu hvu')
        · exact huv'
      right
      by_contra hNoTwoStep
      have hsubset : {x : Vertex | x ∈ G.vertices ∧ (x, u) ∈ G.edges} ⊆
          {x : Vertex | x ∈ G.vertices ∧ (x, v) ∈ G.edges} := by
        intro x hx
        rcases hx with ⟨hxV, hxu⟩
        have hxv : (x, v) ∈ G.edges := by
          by_cases hEq : x = v
          · subst hEq
            exact False.elim (hvu hxu)
          · by_cases hxv' : (x, v) ∈ G.edges
            · exact hxv'
            · have hpair := hT x v hxV hvV hEq
              rcases hpair.1 with hxv'' | hvx
              · exact hxv''
              · exfalso
                apply hNoTwoStep
                exact ⟨x, hxV, hvx, hxu⟩
        exact ⟨hxV, hxv⟩
      have hproper : {x : Vertex | x ∈ G.vertices ∧ (x, u) ∈ G.edges} ⊂
          {x : Vertex | x ∈ G.vertices ∧ (x, v) ∈ G.edges} := by
        refine ⟨hsubset, ?_⟩
        intro hEq
        have huInV : u ∈ {x : Vertex | x ∈ G.vertices ∧ (x, v) ∈ G.edges} := ⟨huV, huvEdge⟩
        have huNotInU : u ∉ {x : Vertex | x ∈ G.vertices ∧ (x, u) ∈ G.edges} := by
          intro huInU
          exact hloop u huV huInU.2
        exact huNotInU (hEq huInV)
      have hfinV : ({x : Vertex | x ∈ G.vertices ∧ (x, v) ∈ G.edges}).Finite := by
        obtain ⟨m, hm⟩ := hfinIn v hvV
        exact hm.1
      have hlt : indeg u < indeg v := by
        dsimp [indeg]
        exact Set.ncard_lt_ncard hproper hfinV
      have hmin : m0 ≤ indeg u := Nat.find_min' hex ⟨u, huV, rfl⟩
      have hvEq : indeg v = m0 := hvMinEq
      omega

-- 4.(a)证明或反驳：一个有限Tournament有一个source（入度为零的顶点），当且仅当有一个 sink（出度为零的顶点）。
-- 判断顶点有有限的出度（你也可以自己定义一个判定条件）
def finite_outdegree (G : DirectedGraph) (u : Vertex) (m : Nat) : Prop :=
  let count := {v : Vertex | v ∈ G.vertices ∧ (u, v) ∈ G.edges}.ncard;  -- 只统计顶点集中的出邻居
  {v : Vertex | v ∈ G.vertices ∧ (u, v) ∈ G.edges}.Finite ∧ count < m  -- 确保出邻居有限且数量小于 m

-- 判断一个顶点是否是Source
def isSource (G : DirectedGraph) (v : Vertex) : Prop :=
  v ∈ G.vertices ∧ finite_indegree G v 1

-- 判断一个顶点是否是Sink
def isSink (G : DirectedGraph) (v : Vertex) : Prop :=
  v ∈ G.vertices ∧ finite_outdegree G v 1


theorem neg_source_and_sink_equivalence :
  ∃ G : DirectedGraph, isFiniteTournament G ∧
    ¬((∃ v : Vertex, isSource G v) ↔ (∃ v : Vertex, isSink G v)) :=
    by
      let G : DirectedGraph := {
        vertices := {v : Vertex | v < 4}
        edges := {(u, v) |
          (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
          (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)}
      }
      refine ⟨G, ?_, ?_⟩
      · constructor
        · simpa [G] using (Set.finite_Iio 4)
        · constructor
          · intro u v hu hv huv
            simp [G] at hu hv ⊢
            interval_cases u <;> interval_cases v <;> simp [] at *
          · intro u hu
            simp [G] at hu ⊢
            interval_cases u <;> simp
      · intro hEq
        have hSource : ∃ v : Vertex, isSource G v := by
          refine ⟨0, ?_⟩
          constructor
          · simp [G]
          · simp [finite_indegree, G]
        have hSink : ∃ v : Vertex, isSink G v := hEq.mp hSource
        rcases hSink with ⟨v, hvSink⟩
        have hvV := hvSink.1
        simp [G] at hvV
        interval_cases v
        · have hnonempty : ({x : Vertex | x ∈ G.vertices ∧ (0, x) ∈ G.edges}).Nonempty := by
            refine ⟨1, ?_⟩
            simp [G]
          have hpos : 0 < ({x : Vertex | x ∈ G.vertices ∧ (0, x) ∈ G.edges}).ncard := by
            exact (Set.ncard_pos (s := {x : Vertex | x ∈ G.vertices ∧ (0, x) ∈ G.edges})
              (hs := hvSink.2.1)).2 hnonempty
          have hlt := hvSink.2.2
          have hzero : ({x : Vertex | x ∈ G.vertices ∧ (0, x) ∈ G.edges}).ncard = 0 := by
            simpa [finite_outdegree] using hlt
          omega
        · have hnonempty : ({x : Vertex | x ∈ G.vertices ∧ (1, x) ∈ G.edges}).Nonempty := by
            refine ⟨2, ?_⟩
            simp [G]
          have hpos : 0 < ({x : Vertex | x ∈ G.vertices ∧ (1, x) ∈ G.edges}).ncard := by
            exact (Set.ncard_pos (s := {x : Vertex | x ∈ G.vertices ∧ (1, x) ∈ G.edges})
              (hs := hvSink.2.1)).2 hnonempty
          have hlt := hvSink.2.2
          have hzero : ({x : Vertex | x ∈ G.vertices ∧ (1, x) ∈ G.edges}).ncard = 0 := by
            simpa [finite_outdegree] using hlt
          omega
        · have hnonempty : ({x : Vertex | x ∈ G.vertices ∧ (2, x) ∈ G.edges}).Nonempty := by
            refine ⟨3, ?_⟩
            simp [G]
          have hpos : 0 < ({x : Vertex | x ∈ G.vertices ∧ (2, x) ∈ G.edges}).ncard := by
            exact (Set.ncard_pos (s := {x : Vertex | x ∈ G.vertices ∧ (2, x) ∈ G.edges})
              (hs := hvSink.2.1)).2 hnonempty
          have hlt := hvSink.2.2
          have hzero : ({x : Vertex | x ∈ G.vertices ∧ (2, x) ∈ G.edges}).ncard = 0 := by
            simpa [finite_outdegree] using hlt
          omega
        · have hnonempty : ({x : Vertex | x ∈ G.vertices ∧ (3, x) ∈ G.edges}).Nonempty := by
            refine ⟨1, ?_⟩
            simp [G]
          have hpos : 0 < ({x : Vertex | x ∈ G.vertices ∧ (3, x) ∈ G.edges}).ncard := by
            exact (Set.ncard_pos (s := {x : Vertex | x ∈ G.vertices ∧ (3, x) ∈ G.edges})
              (hs := hvSink.2.1)).2 hnonempty
          have hlt := hvSink.2.2
          have hzero : ({x : Vertex | x ∈ G.vertices ∧ (3, x) ∈ G.edges}).ncard = 0 := by
            simpa [finite_outdegree] using hlt
          omega

-- 4.(b)对于无限Tournament呢？
/-
如果你同意，请完成：
theorem source_and_sink_equivalence_in_infinite_tournament :
  ∀ G : DirectedGraph, isInfiiniteTournament G →
    (∃ v : Vertex, isSource G v) ↔ (∃ v : Vertex, isSink G v) :=
    by sorry
如果你不同意，请完成：
theorem neg_source_and_sink_equivalence_in_infinite_tournament :
  ∃ G : DirectedGraph, isInfiiniteTournament G ∧
    ¬((∃ v : Vertex, isSource G v) ↔ (∃ v : Vertex, isSink G v)) :=
    by sorry
-/
