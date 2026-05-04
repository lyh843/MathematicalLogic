import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Nat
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

-- 请你证明：存在一个常数 N，当 n 大于 N 时，在 n 个顶点的 Tournament 中，每个顶点都是King
def expandGraph (n : Nat) (G : DirectedGraph) : DirectedGraph where
  vertices := Set.Iio (n + 2)
  edges := {p | p.1 ≠ p.2 ∧
    (if _hu : p.1 < 3 then
      if _hv : p.2 < 3 then
        (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0)
      else
        (0, p.2 - 2) ∈ G.edges
    else
      if _hv : p.2 < 3 then
        (p.1 - 2, 0) ∈ G.edges
      else
        (p.1 - 2, p.2 - 2) ∈ G.edges)}

lemma zero_mem_old {n : Nat} {G : DirectedGraph} (hV : G.vertices = Set.Iio n) (hn : 1 ≤ n) :
    0 ∈ G.vertices := by
  have h0 : 0 < n := by omega
  simpa [hV] using h0

lemma old_mem_of_new {n : Nat} {G : DirectedGraph} (hV : G.vertices = Set.Iio n)
    {u : Nat} (hu : u ∈ (expandGraph n G).vertices) (hu3 : ¬ u < 3) :
    u - 2 ∈ G.vertices := by
  have hu' : u < n + 2 := hu
  have hx : u - 2 < n := by omega
  simpa [hV] using hx

lemma shift_mem_expand {n : Nat} {G : DirectedGraph} (hV : G.vertices = Set.Iio n)
    {x : Nat} (hxV : x ∈ G.vertices) :
    x + 2 ∈ (expandGraph n G).vertices := by
  have hx : x < n := by simpa [hV] using hxV
  simp [expandGraph]
  omega

lemma trio_mem_expand {n : Nat} {G : DirectedGraph} {t : Nat}
    (hn : 1 ≤ n) (ht : t < 3) :
    t ∈ (expandGraph n G).vertices := by
  simp [expandGraph]
  omega

lemma expand_edge_trio_shift {n : Nat} {G : DirectedGraph} {t x : Nat}
    (ht : t < 3) (hx0 : x ≠ 0) (h : (0, x) ∈ G.edges) :
    (t, x + 2) ∈ (expandGraph n G).edges := by
  dsimp [expandGraph]
  refine ⟨?_, ?_⟩
  · have hx3 : 3 ≤ x + 2 := by
      have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
      omega
    exact Nat.ne_of_lt (lt_of_lt_of_le ht hx3)
  · have hnx : ¬ x + 2 < 3 := by
      have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
      omega
    simp [ht, hnx, h]

lemma expand_edge_shift_trio {n : Nat} {G : DirectedGraph} {x t : Nat}
    (hx0 : x ≠ 0) (ht : t < 3) (h : (x, 0) ∈ G.edges) :
    (x + 2, t) ∈ (expandGraph n G).edges := by
  dsimp [expandGraph]
  refine ⟨?_, ?_⟩
  · have hx3 : 3 ≤ x + 2 := by
      have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
      omega
    exact Ne.symm (Nat.ne_of_lt (lt_of_lt_of_le ht hx3))
  · have hnx : ¬ x + 2 < 3 := by
      have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
      omega
    simp [hnx, ht, h]

lemma expand_edge_shift_shift {n : Nat} {G : DirectedGraph} {x y : Nat}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) (h : (x, y) ∈ G.edges) :
    (x + 2, y + 2) ∈ (expandGraph n G).edges := by
  dsimp [expandGraph]
  have hneq : x + 2 ≠ y + 2 := by
    intro hEq
    apply hxy
    omega
  refine ⟨hneq, ?_⟩
  have hnx : ¬ x + 2 < 3 := by
    have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
    omega
  have hny : ¬ y + 2 < 3 := by
    have hy1 : 1 ≤ y := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hy0)
    omega
  simp [hnx, hny, h]

lemma old_edge_of_expand_trio_shift {n : Nat} {G : DirectedGraph} {t x : Nat}
    (ht : t < 3) (hx0 : x ≠ 0)
    (h : (t, x + 2) ∈ (expandGraph n G).edges) : (0, x) ∈ G.edges := by
  have hnx : ¬ x + 2 < 3 := by
    have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
    omega
  simpa [expandGraph, ht, hnx] using h.2

lemma old_edge_of_expand_shift_trio {n : Nat} {G : DirectedGraph} {x t : Nat}
    (hx0 : x ≠ 0) (ht : t < 3)
    (h : (x + 2, t) ∈ (expandGraph n G).edges) : (x, 0) ∈ G.edges := by
  have hnx : ¬ x + 2 < 3 := by
    have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
    omega
  simpa [expandGraph, hnx, ht] using h.2

lemma old_edge_of_expand_shift_shift {n : Nat} {G : DirectedGraph} {x y : Nat}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : (x + 2, y + 2) ∈ (expandGraph n G).edges) : (x, y) ∈ G.edges := by
  have hnx : ¬ x + 2 < 3 := by
    have hx1 : 1 ≤ x := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hx0)
    omega
  have hny : ¬ y + 2 < 3 := by
    have hy1 : 1 ≤ y := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hy0)
    omega
  simpa [expandGraph, hnx, hny] using h.2

lemma expandGraph_tournament {n : Nat} {G : DirectedGraph}
    (hn : 1 ≤ n) (hT : isTournament G) (hV : G.vertices = Set.Iio n) :
    isTournament (expandGraph n G) := by
  constructor
  · intro u v hu hv huv
    have hpair := hT.1
    by_cases hu3 : u < 3
    · by_cases hv3 : v < 3
      · constructor
        · interval_cases u <;> interval_cases v <;> simp [expandGraph] at hu hv huv ⊢
        · intro hboth
          interval_cases u <;> interval_cases v <;> simp [expandGraph] at hu hv huv hboth
      · have hv_old : v - 2 ∈ G.vertices := old_mem_of_new hV hv hv3
        have hv_ge : 3 ≤ v := Nat.le_of_not_lt hv3
        have hv_two : 2 < v := lt_of_lt_of_le (by decide : 2 < 3) hv_ge
        have hvpos : 0 < v - 2 := Nat.sub_pos_of_lt hv_two
        have hv0 : v - 2 ≠ 0 := Nat.ne_of_gt hvpos
        have h0V : 0 ∈ G.vertices := zero_mem_old hV hn
        have hor := hpair 0 (v - 2) h0V hv_old hv0.symm
        have hv_eq : v = (v - 2) + 2 := by
          symm
          exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hv_ge)
        constructor
        · rcases hor.1 with h | h
          · left
            rw [hv_eq]
            exact expand_edge_trio_shift hu3 hv0 h
          · right
            rw [hv_eq]
            exact expand_edge_shift_trio hv0 hu3 h
        · intro hboth
          have h1 : (0, v - 2) ∈ G.edges := by
            rw [hv_eq] at hboth
            exact old_edge_of_expand_trio_shift hu3 hv0 hboth.1
          have h2 : (v - 2, 0) ∈ G.edges := by
            rw [hv_eq] at hboth
            exact old_edge_of_expand_shift_trio hv0 hu3 hboth.2
          exact hor.2 ⟨h1, h2⟩
    · by_cases hv3 : v < 3
      · have hu_old : u - 2 ∈ G.vertices := old_mem_of_new hV hu hu3
        have hu_ge : 3 ≤ u := Nat.le_of_not_lt hu3
        have hu_two : 2 < u := lt_of_lt_of_le (by decide : 2 < 3) hu_ge
        have hupos : 0 < u - 2 := Nat.sub_pos_of_lt hu_two
        have hu0 : u - 2 ≠ 0 := Nat.ne_of_gt hupos
        have h0V : 0 ∈ G.vertices := zero_mem_old hV hn
        have hor := hpair (u - 2) 0 hu_old h0V hu0
        have hu_eq : u = (u - 2) + 2 := by
          symm
          exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hu_ge)
        constructor
        · rcases hor.1 with h | h
          · left
            rw [hu_eq]
            exact expand_edge_shift_trio hu0 hv3 h
          · right
            rw [hu_eq]
            exact expand_edge_trio_shift hv3 hu0 h
        · intro hboth
          have h1 : (u - 2, 0) ∈ G.edges := by
            rw [hu_eq] at hboth
            exact old_edge_of_expand_shift_trio hu0 hv3 hboth.1
          have h2 : (0, u - 2) ∈ G.edges := by
            rw [hu_eq] at hboth
            exact old_edge_of_expand_trio_shift hv3 hu0 hboth.2
          exact hor.2 ⟨h1, h2⟩
      · have hu_old : u - 2 ∈ G.vertices := old_mem_of_new hV hu hu3
        have hv_old : v - 2 ∈ G.vertices := old_mem_of_new hV hv hv3
        have hu_ge : 3 ≤ u := Nat.le_of_not_lt hu3
        have hv_ge : 3 ≤ v := Nat.le_of_not_lt hv3
        have hu_two : 2 < u := lt_of_lt_of_le (by decide : 2 < 3) hu_ge
        have hv_two : 2 < v := lt_of_lt_of_le (by decide : 2 < 3) hv_ge
        have hupos : 0 < u - 2 := Nat.sub_pos_of_lt hu_two
        have hvpos : 0 < v - 2 := Nat.sub_pos_of_lt hv_two
        have hu0 : u - 2 ≠ 0 := Nat.ne_of_gt hupos
        have hv0 : v - 2 ≠ 0 := Nat.ne_of_gt hvpos
        have hu_eq : u = (u - 2) + 2 := by
          symm
          exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hu_ge)
        have hv_eq : v = (v - 2) + 2 := by
          symm
          exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hv_ge)
        have huv_old : u - 2 ≠ v - 2 := by
          intro hEq
          apply huv
          calc
            u = (u - 2) + 2 := hu_eq
            _ = (v - 2) + 2 := by rw [hEq]
            _ = v := hv_eq.symm
        have hor := hpair (u - 2) (v - 2) hu_old hv_old huv_old
        constructor
        · rcases hor.1 with h | h
          · left
            rw [hu_eq, hv_eq]
            exact expand_edge_shift_shift hu0 hv0 huv_old h
          · right
            rw [hv_eq, hu_eq]
            exact expand_edge_shift_shift hv0 hu0 huv_old.symm h
        · intro hboth
          have h1 : (u - 2, v - 2) ∈ G.edges := by
            rw [hu_eq, hv_eq] at hboth
            exact old_edge_of_expand_shift_shift hu0 hv0 hboth.1
          have h2 : (v - 2, u - 2) ∈ G.edges := by
            rw [hv_eq, hu_eq] at hboth
            exact old_edge_of_expand_shift_shift hv0 hu0 hboth.2
          exact hor.2 ⟨h1, h2⟩
  · intro u hu huu
    exact huu.1 rfl

def AllKingsOn (n : Nat) : Prop :=
  ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices = Set.Iio n ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v

lemma extend_allKingsOn {n : Nat} (hn : 1 ≤ n) :
    AllKingsOn n → AllKingsOn (n + 2) := by
  intro h
  rcases h with ⟨G, hT, hV, hK⟩
  refine ⟨expandGraph n G, expandGraph_tournament hn hT hV, rfl, ?_⟩
  have hloop := hT.2
  have h0V : 0 ∈ G.vertices := zero_mem_old hV hn
  have hk0 : isKing G 0 := hK 0 h0V
  intro v hv
  by_cases hv3 : v < 3
  · refine ⟨hv, ?_⟩
    intro u hu huv
    by_cases hu3 : u < 3
    · interval_cases v <;> interval_cases u <;> simp [expandGraph] at hv hu huv ⊢
      · exact ⟨1, trio_mem_expand (G := G) hn (by decide), by simp, by simp⟩
      · exact ⟨2, trio_mem_expand (G := G) hn (by decide), by simp, by simp⟩
      · exact ⟨0, trio_mem_expand (G := G) hn (by omega), by simp, by simp⟩
    · have hu_old : u - 2 ∈ G.vertices := old_mem_of_new hV hu hu3
      have hu_ge : 3 ≤ u := Nat.le_of_not_lt hu3
      have hu_two : 2 < u := lt_of_lt_of_le (by decide : 2 < 3) hu_ge
      have hupos : 0 < u - 2 := Nat.sub_pos_of_lt hu_two
      have hu0 : u - 2 ≠ 0 := Nat.ne_of_gt hupos
      have hu_eq : u = (u - 2) + 2 := by
        symm
        exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hu_ge)
      have hreach := hk0.2 (u - 2) hu_old hu0
      rcases hreach with hdir | ⟨w, hwV, h0w, hwu⟩
      · left
        rw [hu_eq]
        exact expand_edge_trio_shift hv3 hu0 hdir
      · have hw0 : w ≠ 0 := by
          intro hwEq
          subst hwEq
          exact hloop 0 h0V h0w
        have hwne : w ≠ u - 2 := by
          intro hwEq
          subst hwEq
          exact hloop (u - 2) hu_old hwu
        right
        refine ⟨w + 2, shift_mem_expand hV hwV, ?_, ?_⟩
        · exact expand_edge_trio_shift hv3 hw0 h0w
        · rw [hu_eq]
          exact expand_edge_shift_shift hw0 hu0 hwne hwu
  · have hv_old : v - 2 ∈ G.vertices := old_mem_of_new hV hv hv3
    have hv_ge : 3 ≤ v := Nat.le_of_not_lt hv3
    have hv_two : 2 < v := lt_of_lt_of_le (by decide : 2 < 3) hv_ge
    have hvpos : 0 < v - 2 := Nat.sub_pos_of_lt hv_two
    have hv0 : v - 2 ≠ 0 := Nat.ne_of_gt hvpos
    have hv_eq : v = (v - 2) + 2 := by
      symm
      exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hv_ge)
    have hkx : isKing G (v - 2) := hK (v - 2) hv_old
    refine ⟨hv, ?_⟩
    intro u hu huv
    by_cases hu3 : u < 3
    · have hreach := hkx.2 0 h0V hv0.symm
      rcases hreach with hdir | ⟨w, hwV, hxw, hw0edge⟩
      · left
        rw [hv_eq]
        exact expand_edge_shift_trio hv0 hu3 hdir
      · have hw0 : w ≠ 0 := by
          intro hwEq
          subst hwEq
          exact hloop 0 h0V hw0edge
        have hwx : w ≠ v - 2 := by
          intro hwEq
          subst hwEq
          exact hloop (v - 2) hv_old hxw
        right
        refine ⟨w + 2, shift_mem_expand hV hwV, ?_, ?_⟩
        · rw [hv_eq]
          exact expand_edge_shift_shift hv0 hw0 hwx.symm hxw
        · exact expand_edge_shift_trio hw0 hu3 hw0edge
    · have hu_old : u - 2 ∈ G.vertices := old_mem_of_new hV hu hu3
      have hu_ge : 3 ≤ u := Nat.le_of_not_lt hu3
      have hu_two : 2 < u := lt_of_lt_of_le (by decide : 2 < 3) hu_ge
      have hupos : 0 < u - 2 := Nat.sub_pos_of_lt hu_two
      have hu0 : u - 2 ≠ 0 := Nat.ne_of_gt hupos
      have hu_eq : u = (u - 2) + 2 := by
        symm
        exact Nat.sub_add_cancel (le_trans (by decide : 2 <= 3) hu_ge)
      have huv_old : u - 2 ≠ v - 2 := by
        intro hEq
        apply huv
        calc
          u = (u - 2) + 2 := hu_eq
          _ = (v - 2) + 2 := by rw [hEq]
          _ = v := hv_eq.symm
      have hreach := hkx.2 (u - 2) hu_old huv_old
      rcases hreach with hdir | ⟨w, hwV, hxw, hwy⟩
      · left
        rw [hv_eq, hu_eq]
        exact expand_edge_shift_shift hv0 hu0 huv_old.symm hdir
      · have hwx : w ≠ v - 2 := by
          intro hwEq
          subst hwEq
          exact hloop (v - 2) hv_old hxw
        have hwyne : w ≠ u - 2 := by
          intro hwEq
          subst hwEq
          exact hloop (u - 2) hu_old hwy
        by_cases hw0 : w = 0
        · subst hw0
          right
          refine ⟨0, trio_mem_expand (G := G) hn (by omega), ?_, ?_⟩
          · rw [hv_eq]
            exact expand_edge_shift_trio hv0 (by omega) hxw
          · rw [hu_eq]
            exact expand_edge_trio_shift (by omega) hu0 hwy
        · right
          refine ⟨w + 2, shift_mem_expand hV hwV, ?_, ?_⟩
          · rw [hv_eq]
            exact expand_edge_shift_shift hv0 hw0 hwx.symm hxw
          · rw [hu_eq]
            exact expand_edge_shift_shift hw0 hu0 hwyne hwy

def graph5 : DirectedGraph where
  vertices := Set.Iio 5
  edges := {(u, v) |
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨
    (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 0) ∨
    (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1)}

def graph6 : DirectedGraph where
  vertices := Set.Iio 6
  edges := {(u, v) |
    (u = 0 ∧ v = 4) ∨ (u = 0 ∧ v = 5) ∨
    (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨
    (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) ∨
    (u = 5 ∧ v = 2) ∨ (u = 5 ∧ v = 3) ∨ (u = 5 ∧ v = 4)}

theorem base5 : AllKingsOn 5 := by
  refine ⟨graph5, ?_, rfl, ?_⟩
  · constructor
    · intro u v hu hv huv
      simp [graph5] at hu hv ⊢
      interval_cases u <;> interval_cases v <;> simp at *
    · intro u hu
      simp [graph5] at hu ⊢
      interval_cases u <;> simp
  · intro v hv
    simp [graph5] at hv ⊢
    interval_cases v <;> constructor <;> simp [graph5]
    all_goals
      intro u hu huv
      interval_cases u <;> simp at huv ⊢
      all_goals first | decide

theorem base6 : AllKingsOn 6 := by
  refine ⟨graph6, ?_, rfl, ?_⟩
  · constructor
    · intro u v hu hv huv
      simp [graph6] at hu hv ⊢
      interval_cases u <;> interval_cases v <;> simp at *
    · intro u hu
      simp [graph6] at hu ⊢
      interval_cases u <;> simp
  · intro v hv
    simp [graph6] at hv ⊢
    interval_cases v <;> constructor <;> simp [graph6]
    all_goals
      intro u hu huv
      interval_cases u <;> simp at huv ⊢
      all_goals first | decide

theorem odd_allKingsOn : ∀ k : Nat, AllKingsOn (2 * k + 5)
  | 0 => by simpa using base5
  | k + 1 => by
      have hk : AllKingsOn (2 * k + 5) := odd_allKingsOn k
      have hstep := extend_allKingsOn (n := 2 * k + 5) (by omega) hk
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep

theorem even_allKingsOn : ∀ k : Nat, AllKingsOn (2 * k + 6)
  | 0 => by simpa using base6
  | k + 1 => by
      have hk : AllKingsOn (2 * k + 6) := even_allKingsOn k
      have hstep := extend_allKingsOn (n := 2 * k + 6) (by omega) hk
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep

theorem all_kings_for_large_n :
  ∃ N : Nat, ∀ n ≥ N, ∃ G : DirectedGraph,
    isTournament G ∧
    G.vertices.ncard = n ∧
    ∀ v : Vertex, v ∈ G.vertices → isKing G v := by
  refine ⟨5, ?_⟩
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hk : ∃ k : Nat, n = 2 * k + 6 := by
      refine ⟨n / 2 - 3, ?_⟩
      omega
    rcases hk with ⟨k, rfl⟩
    rcases even_allKingsOn k with ⟨G, hT, hV, hK⟩
    refine ⟨G, hT, ?_, hK⟩
    simp [hV]
  · have hk : ∃ k : Nat, n = 2 * k + 5 := by
      refine ⟨n / 2 - 2, ?_⟩
      omega
    rcases hk with ⟨k, rfl⟩
    rcases odd_allKingsOn k with ⟨G, hT, hV, hK⟩
    refine ⟨G, hT, ?_, hK⟩
    simp [hV]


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
