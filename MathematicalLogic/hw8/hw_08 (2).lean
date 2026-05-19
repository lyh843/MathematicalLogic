import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

-- import Mathlib.Data.Set.Finite.Basic
-- import Mathlib.Data.Fintype.Basic
-- import Mathlib.Data.Finset.Max
-- import Mathlib.Order.Interval.Set.Nat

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
  (∃ v : Vertex, v ∈ G.vertices) ∧
  (∀ v ∈ G.vertices, (v, v) ∉ G.edges) ∧
  (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, (u ≠ v) → ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) ∧ ¬ ((u, v) ∈ G.edges ∧ (v, u) ∈ G.edges))
-- 请你完成：判断一个顶点是否是King
def isKing (G : DirectedGraph) (v : Vertex) : Prop :=
  ∀ u ∈ G.vertices, u ≠ v → (
    (v, u) ∈ G.edges ∨ (
      ∃ w ∈ G.vertices, (v, w) ∈ G.edges ∧ (w, u) ∈ G.edges
    )
  )

-- 定义有限Tournament
def isFiniteTournament (G : DirectedGraph) : Prop :=
  G.vertices.Finite  ∧ isTournament G

-- 定义无限Tournament
def isInfiniteTournament (G : DirectedGraph) : Prop :=
  (¬G.vertices.Finite ) ∧ isTournament G

-- 定义出邻居
def outNeighbors (G : DirectedGraph) (v : Vertex) : Set Vertex :=
  {u : Vertex | u ∈ G.vertices ∧ (v, u) ∈ G.edges}
-- 出邻居集的基数即为出度
noncomputable def outDegree (G : DirectedGraph) (v : Vertex) : Nat :=
  (outNeighbors G v).ncard

-- 定义入邻居
def inNeighbors (G : DirectedGraph) (v : Vertex) : Set Vertex :=
  {u : Vertex | u ∈ G.vertices ∧ (u,v) ∈ G.edges}
-- 入邻居集的基数即为入度
noncomputable def inDegree (G : DirectedGraph) (v : Vertex) : Nat :=
  (inNeighbors G v).ncard

-- 1.(a)证明每个有限Tournament中都存在一个King
-- Hint：考虑证明出度最大的节点是King
theorem king_in_finite_tournament (G : DirectedGraph) (h : isFiniteTournament G) :
  ∃ v : Vertex, isKing G v :=
  by
    -- 拆分假设
    classical
    rcases h with ⟨ hFinite, hTournament ⟩
    rcases hTournament with ⟨ hNoEmpty, hLoop, hPair ⟩

    -- 定义顶点集合是一个有限的并且非空的
    have : Finite {v : Vertex // v ∈ G.vertices} := hFinite.to_subtype
    have : Nonempty {v : Vertex // v ∈ G.vertices} := by
      rcases hNoEmpty with ⟨ v, hv ⟩
      exact ⟨ ⟨ v, hv ⟩ ⟩

    -- 从顶点集合中取出一个出度最大的点 u，并把问题转换成证 u 是 king 节点。
    obtain ⟨ u, huMax ⟩ :=
      Finite.exists_max (f := fun v : {v : Vertex // v ∈ G.vertices} => outDegree G v.1)
    refine ⟨ u.1, ?_ ⟩

    -- 假设一个点 x，x ≠ u
    intro x hx hx_ne

    -- 出邻居是有限的
    have hFiniteOut : ∀ v : Vertex, (outNeighbors G v).Finite := by
      intro v
      apply hFinite.subset
      intro y hy
      exact hy.1

    have hu_ne_x : u.1 ≠ x := by exact hx_ne.symm

    -- 分king节点的两种情况去讨论
    by_cases hux : (u.1, x) ∈ G.edges
    · exact Or.inl hux
    -- 由于 (u, x)不在，因此一定有 (x, u)这条边
    · have hxu : (x, u.1) ∈ G.edges := by
        rcases hPair u.1 u.2 x hx hu_ne_x with ⟨ hdir, _ ⟩
        rcases hdir with hux' | hux
        · exact False.elim (hux hux')
        · exact hux
    -- 假设存在一个 w，满足 u 是king
      by_cases hx2 : ∃ w ∈ G.vertices, (u.1, w) ∈ G.edges ∧ (w, x) ∈ G.edges
      · exact Or.inr hx2
    -- 证明 x 的出领居包含 u 和 u 的出领居
      · have hsubset : insert u.1 (outNeighbors G u.1) ⊆ outNeighbors G x := by
          intro y hy
          rcases hy with rfl | hy
          · exact ⟨ u.2, hxu ⟩
          · rcases hy with ⟨ hyv, huy ⟩
            have hy_ne_x : y ≠ x := by
              intro hyx
              exact hux (hyx ▸ huy)
            rcases hPair y hyv x hx hy_ne_x with ⟨ hdir, _ ⟩
            have hxy : (x, y) ∈ G.edges := by
              rcases hdir with hyx | hxy
              · exfalso
                exact hx2 ⟨ y, hyv, huy, hyx ⟩
              · exact hxy
            exact ⟨ hyv, hxy ⟩
      -- u 不在 u 的出邻居里面
        have hu_not_mem : u.1 ∉ outNeighbors G u.1 := by
            intro huu
            exact hLoop u.1 u.2 huu.2
      -- 因此 x 的出度是大于 u 的出度的，这与 u 是最大出度点的前提矛盾。
        have hbig : outDegree G u.1 + 1 ≤ outDegree G x := by
          calc
            outDegree G u.1 + 1 = (insert u.1 (outNeighbors G u.1)).ncard := by
              symm
              simpa [outDegree] using
                (Set.ncard_insert_of_notMem (s := outNeighbors G u.1) hu_not_mem (hFiniteOut u.1))
            _ ≤ (outNeighbors G x).ncard := Set.ncard_le_ncard hsubset (hFiniteOut x)
            _ = outDegree G x := rfl
        have hmax : outDegree G x ≤ outDegree G u.1 := by
          simpa using huMax ⟨ x, hx ⟩
        omega

-- 1.(b)证明存在没有King的无限Tournament
def intEncode : Int → Nat
  | .ofNat 0 => 0
  | .ofNat (n + 1) => 2 * n + 1
  | .negSucc n => 2 * n + 2

def intDecode : Nat → Int
  | 0 => 0
  | n + 1 => if n % 2 = 0 then Int.ofNat (n / 2 + 1) else Int.negSucc (n / 2)

lemma intEncode_intDecode (n : Nat) : intEncode (intDecode n) = n := by
  cases n with
  | zero => rfl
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

theorem infinite_tournament_without_king :
  ∃ G : DirectedGraph, isInfiniteTournament G ∧
    (∀ v : Vertex, ¬ isKing G v) := by
    let G : DirectedGraph := {
      vertices := Set.univ
      edges := {(u, v) | intDecode u < intDecode v}
    }
    refine Exists.intro G ?_
    constructor
    · constructor
      · simpa [G] using (Set.infinite_univ : Set.Infinite (Set.univ : Set Vertex)).not_finite
      · constructor
        · refine ⟨0, by simp [G]⟩
        · constructor
          · intro u _
            simp [G]
          · intro u _ v _ huv
            have hne : intDecode u ≠ intDecode v := by
              intro hEq
              apply huv
              exact intDecode_injective hEq
            constructor
            · exact (lt_or_gt_of_ne hne).elim Or.inl Or.inr
            · intro hboth
              simp [G] at hboth
              exact lt_asymm hboth.1 hboth.2
    · intro v hvKing
      let u : Vertex := intEncode (intDecode v - 1)
      have hu_ne : u ≠ v := by
        intro hEq
        have := congrArg intDecode hEq
        simp [u, intDecode_intEncode] at this
      have hreach := hvKing u (by simp [G]) hu_ne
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


-- 2.(a)bu dui

-- 请你证明：存在一个常数 N，当 n 大于 N 时，在 n 个顶点的 Tournament 中，每个顶点都是King
theorem all_kings_for_large_n :
  ∃ N : Nat, ∀ n ≥ N, ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices.ncard = n ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v := by
  sorry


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
-- 3.假设在一个无限的Tournament中，每个顶点都有有限的“in-degree”（即只有有限多的边指向该顶点）。证明在其中存在一个King。
-- Hint：利用Compactness Theorem
-- 你也可以不使用Compactness Theorem而直接对诱导子图的king验证其为原图的king

-- 判断顶点有有限的入度（你也可以自己定义一个判定条件）
def finite_indegree (G : DirectedGraph) (v : Vertex) (m : Nat) : Prop :=
  let count := {u : Vertex | (u, v) ∈ G.edges}.ncard;  -- 计算指向 v 的所有顶点数
  count < m  -- 确保指向 v 的顶点数小于 m

def finite_indegree_in_infinite_tournament :
  ∀ G : DirectedGraph, isInfiniteTournament G → (∀ v : Vertex, v ∈ G.vertices → (∃ m : Nat, finite_indegree G v m)) →
  ∃ v : Vertex, isKing G v :=
  by sorry

-- 4.(a)证明或反驳：一个有限Tournament有一个source（入度为零的顶点），当且仅当有一个 sink（出度为零的顶点）。
-- 判断顶点有有限的出度（你也可以自己定义一个判定条件）
def finite_outdegree (G : DirectedGraph) (u : Vertex) (m : Nat) : Prop :=
  let count := {v : Vertex | (u, v) ∈ G.edges}.ncard;  -- 计算 u 指向的所有顶点数
  count < m  -- 确保 u 指向的顶点数小于 m

-- 判断一个顶点是否是Source
def isSource (G : DirectedGraph) (v : Vertex) : Prop :=
  finite_indegree G v 1

-- 判断一个顶点是否是Sink
def isSink (G : DirectedGraph) (v : Vertex) : Prop :=
  finite_outdegree G v 1


--如果你同意，请完成：
theorem source_and_sink_equivalence :
  ∀ G : DirectedGraph, isFiniteTournament G →
    (∃ v : Vertex, isSource G v) ↔ (∃ v : Vertex, isSink G v) :=
    by sorry
--如果你不同意，请完成：
theorem neg_source_and_sink_equivalence :
  ∃ G : DirectedGraph, isFiniteTournament G ∧
    ¬((∃ v : Vertex, isSource G v) ↔ (∃ v : Vertex, isSink G v)) :=
    by sorry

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
