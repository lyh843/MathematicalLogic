import Mathlib

set_option autoImplicit false

/-!
# 第 11 次作业：元语言与对象语言

本次作业讨论的是算术语言的一个片段，以及它在自然数上的标准解释：

  `N = (Nat; 0, S, +, *)`.

重点是区分两层语言：

* 对象语言中的项和公式：在 Lean 中分别由归纳类型 `Term` 和 `Formula`
  表示；
* 元语言中的断言：例如“某个对象语言公式定义了 `Nat` 上的某个关系”。

变量用自然数下标表示。因此教材中的变量 `v₁`, `v₂`, `v₃`, ...
在下面分别写作 `v 1`, `v 2`, `v 3`, ...
-/

namespace HW11

noncomputable section

/-!
## 题目 0：对象语言的语法和语义

本题要求你自己定义对象语言的语法和语义。请根据下面的自然语言说明，
在指定位置写出 Lean 代码。

注意：在你完成 `Term`、`Formula` 以及相应的 `eval` 之前，本文件后面的
内容会因为缺少定义而暂时无法通过 Lean 检查。这是本题的正常设计。

### 0.1 项的语法

请在下面定义归纳类型 `Term`，表示算术对象语言中的项。它应该包含：

* `var i` 表示变量 `vᵢ`；
* `zero` 表示常数 `0`；
* `succ t` 表示后继项 `S t`；
* `add t u` 表示加法项 `t + u`；
* `mul t u` 表示乘法项 `t · u`。
-/

-- 请在这里写出 `Term` 的归纳定义。
inductive Term : Type
| var : Nat → Term
| zero : Term
| succ : Term → Term
| add : Term → Term → Term
| mul : Term → Term → Term

namespace Term

/-!
### 0.2 项的语义

请补全 `Term.eval`。它的类型是

  `Term → (Nat → Nat) → Nat`

其中 `σ : Nat → Nat` 是变量赋值，`σ i` 表示变量 `vᵢ` 的值。
也就是说，`Term.eval t σ` 应该是在赋值 `σ` 下项 `t` 所表示的自然数。
-/

def eval : Term → (Nat → Nat) → Nat
| var i, σ => σ i
| zero, σ => 0
| succ t, σ => Nat.succ (eval t σ)
| add t u, σ => eval t σ + eval u σ
| mul t u, σ => eval t σ * eval u σ

end Term

/-!
### 0.3 公式的语法

请在下面定义归纳类型 `Formula`，表示算术对象语言中的公式。它应该包含：

* `equal t u` 表示原子公式 `t = u`；
* `falsum` 表示假命题 `⊥`；
* `imp φ ψ` 表示蕴含 `φ → ψ`；
* `and φ ψ` 表示合取 `φ ∧ ψ`；
* `or φ ψ` 表示析取 `φ ∨ ψ`；
* `not φ` 表示否定 `¬ φ`；
* `forallE i φ` 表示全称量词 `∀ vᵢ, φ`；
* `existsE i φ` 表示存在量词 `∃ vᵢ, φ`。
-/

-- 请在这里写出 `Formula` 的归纳定义。

inductive Formula : Type
| equal : Term → Term → Formula
| falsum : Formula
| imp : Formula → Formula → Formula
| and : Formula → Formula → Formula
| or : Formula → Formula → Formula
| not : Formula → Formula
| forallE : Nat → Formula → Formula
| existsE : Nat → Formula → Formula

namespace Formula

end Formula

/-!
### 0.4 更新变量赋值

请补全 `update`。表达式 `update σ i a` 应该表示：在原赋值 `σ` 的基础上，
把变量 `vᵢ` 的值改成 `a`，其他变量的值保持不变。
-/

def update (σ : Nat → Nat) (i a : Nat) : Nat → Nat :=
  fun j => if j = i then a else σ j

namespace Formula

/-!
### 0.5 公式的语义

请补全 `Formula.eval`。它的类型是

  `Formula → (Nat → Nat) → Prop`

也就是说，`Formula.eval φ σ` 是对象语言公式 `φ` 在赋值 `σ` 下的语义，
即 Lean 元语言中的一个命题。

特别注意量词的解释：解释 `∀ vᵢ, φ` 或 `∃ vᵢ, φ` 时，需要用 `update`
临时改变变量 `vᵢ` 的取值。
-/

def eval : Formula → (Nat → Nat) → Prop
| equal t u, σ => (Term.eval t σ) = (Term.eval u σ)
| falsum, σ => False
| imp φ ψ, σ => eval φ σ → eval ψ σ
| and φ ψ, σ => eval φ σ ∧ eval ψ σ
| or φ ψ, σ => eval φ σ ∨ eval ψ σ
| not φ, σ => ¬ eval φ σ
| forallE t φ, σ => ∀ a : Nat, eval φ (update σ t a)
| existsE t φ, σ => ∃ a : Nat, eval φ (update σ t a)


end Formula

/-!
完成 `Term` 的定义之后，可以取消下面四行注释，作为书写对象语言项时的简写。
例如，教材里的变量 `v₁` 可以写作 `v 1`，对象语言中的 `SS0` 可以写作 `two`。
-/

def v (i : Nat) : Term := Term.var i
def zero : Term := Term.zero
def one : Term := Term.succ zero
def two : Term := Term.succ one

/-!
下面三个定义是元语言中的“可定义性”断言。

`DefinesUnary φ P` 表示对象语言公式 `φ` 定义了一元性质 `P`：
把自由变量 `v₁` 赋值为 `n` 后，`φ` 为真，当且仅当 `P n` 为真。

`DefinesBinary φ R` 和 `DefinesTernary φ R` 类似，分别用 `v₁, v₂`
以及 `v₁, v₂, v₃` 作为自由变量来定义二元关系和三元关系。
没有用到的其他变量统一赋值为 `0`。
-/

def DefinesUnary (φ : Formula) (P : Nat → Prop) : Prop :=
  ∀ n : Nat, Formula.eval φ (fun i => if i = 1 then n else 0) ↔ P n

def DefinesBinary (φ : Formula) (R : Nat → Nat → Prop) : Prop :=
  ∀ m n : Nat,
    Formula.eval φ (fun i => if i = 1 then m else if i = 2 then n else 0) ↔ R m n

def DefinesTernary (φ : Formula) (R : Nat → Nat → Nat → Prop) : Prop :=
  ∀ m n p : Nat,
    Formula.eval φ
      (fun i => if i = 1 then m else if i = 2 then n else if i = 3 then p else 0)
      ↔ R m n p

/-!
## 题目 1

教材中说，序关系

  `{(m, n) | m < n}`

在结构 `N` 中可以由下面这个对象语言公式定义：

  `∃ v₃, v₁ + S v₃ = v₂`.

请把这个公式写成一个类型为 `Formula` 的 Lean 对象，并证明它确实定义了
元语言中 `Nat` 上通常的 `<` 关系。
-/

def ltFormula: Formula :=
  Formula.existsE 3 (Formula.equal (Term.add (v 1) (Term.succ (v 3))) (v 2))

theorem ltFormula_correct : DefinesBinary ltFormula (fun m n => m < n) := by
  intro m n
  change (∃ k : Nat, m + Nat.succ k = n) ↔ m < n
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    rw [← hk]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    use k
    rw [hk]
    omega

/-!
## 题目 2

教材中说，每个自然数都是可定义元素。例如，单元素集合 `{2}` 可以由公式

  `v₁ = S S 0`

定义。

请给出这个对象语言公式，并证明它定义的正是单元素集合 `{2}`。
-/

def twoFormula : Formula := Formula.equal (v 1) two

theorem twoFormula_correct : DefinesUnary twoFormula (fun n => n = 2) := by
  intro n
  rw [twoFormula, v, two, Formula.eval, Term.eval]
  rfl

/-!
## 题目 3

教材先用额外的参数 `1` 和 `<` 写出素数的定义：

  `1 < v₁ ∧ ∀ v₂ ∀ v₃ (v₁ = v₂ · v₃ → v₂ = 1 ∨ v₃ = 1)`.

但是 `1` 和 `<` 本身也可以在 `N` 中定义，因此并不需要把它们加入对象语言
作为新的基本符号，而是可以把它们的定义代入进去。

本题采用下面这个元语言中的素数谓词；它的写法与上面的教材公式相匹配。
-/

def IsPrime (n : Nat) : Prop :=
  1 < n ∧ ∀ a b : Nat, n = a * b → a = 1 ∨ b = 1

/-!
请用一个对象语言公式定义素数集合。公式中只能使用
`0`, `S`, `+`, `*`, `=`, 布尔联结词和量词；不要把 `1` 或 `<`
当作对象语言的基本符号加入。
-/

def ltOneFormula : Formula :=
  Formula.existsE 2 (Formula.equal (Term.add (Term.succ Term.zero) (Term.succ (v 2))) (v 1))

def primeFormula : Formula :=
  Formula.and ltOneFormula (
    Formula.forallE 2 (
      Formula.forallE 3 (
        Formula.imp
          (Formula.equal (v 1) (Term.mul (v 2) (v 3)))
          (Formula.or (Formula.equal (v 2) one) (Formula.equal (v 3) one))
      )
    )
  )

theorem primeFormula_correct : DefinesUnary primeFormula IsPrime := by
  intro n
  have hlt : (∃ k : Nat, 1 + Nat.succ k = n) ↔ 1 < n := by
    constructor
    · intro h
      rcases h with ⟨k, hk⟩
      rw [← hk]
      omega
    · intro h
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      use k
      omega
  unfold primeFormula IsPrime ltOneFormula
  simp [Formula.eval, Term.eval, v, one, update]
  rw [hlt]
  rfl

/-!
## 题目 4

指数关系

  `{(m, n, p) | p = m ^ n}`

在这个结构中也是可定义的。这个结论的证明并不平凡，因此不要求给出证明。

本题只要求把“指数关系是可定义的”这一元语言断言形式化为一个 Lean 命题。
-/
def ExpDefinable : Prop :=
  ∃ φ : Formula, DefinesTernary φ (fun m n p => p = m ^ n)

/-!
## 题目 5

现在尝试用对象语言的项 `Term` 来构造整数。注意：`Term` 本身只是语法，
只有在给定变量赋值 `σ : Nat → Nat` 后，项才会通过 `Term.eval` 解释成
自然数。

因此，本题固定一个赋值 `σ`，把项对 `(t, u) : Term × Term` 看作形式差

  `Term.eval t σ - Term.eval u σ`.

为了避免在自然数上直接使用减法，两个项对 `(t, u)` 和 `(s, r)` 表示同一个
整数，当且仅当

  `Term.eval t σ + Term.eval r σ = Term.eval s σ + Term.eval u σ`.

请完成下面四步：

1. 定义固定赋值 `σ` 下项对之间的等价关系 `TermIntRelAt σ`；
2. 证明它是等价关系；
3. 用这个等价关系定义 `TermIntSetoidAt σ`；
4. 定义类型 `TermIntAt σ := Quotient (TermIntSetoidAt σ)`。

这里用到三个 Lean 元语言概念：

* `Equivalence R` 表示关系 `R` 满足自反性、对称性和传递性；
* `Setoid α` 是类型 `α` 上的一个等价关系，连同“它确实是等价关系”的证明；
* `Quotient s` 是把类型中的元素按照 setoid `s` 的等价关系分组后得到的商类型。
-/

def TermIntRelAt (σ : Nat → Nat) (p q : Term × Term) : Prop :=
  Term.eval p.1 σ + Term.eval q.2 σ = Term.eval q.1 σ + Term.eval p.2 σ

theorem TermIntRelAt_equiv (σ : Nat → Nat) :
    Equivalence (TermIntRelAt σ) := by
  constructor
  · intro p
    simp [TermIntRelAt]
  · intro p q
    simp [TermIntRelAt]
    omega
  · intro p q m
    simp [TermIntRelAt]
    omega

def TermIntSetoidAt (σ : Nat → Nat) : Setoid (Term × Term) where
  r := TermIntRelAt σ
  iseqv := TermIntRelAt_equiv σ

def TermIntAt (σ : Nat → Nat) : Type :=
  Quotient (TermIntSetoidAt σ)

/-!
## 题目 6

有理数也可以用商类型构造。本题给出两个可选分支：

* 分支 A：直接使用 Lean 已有的整数类型 `Int` 作为分子和分母；
* 分支 B：固定赋值 `σ` 后，先用上一题的 `TermIntAt σ` 构造整数类型，
  再把 `TermIntAt σ` 的等价类解释为 Lean 整数，并由此构造有理数。

你可以选择其中一个分支完成；如果想挑战更完整的形式化，也可以两个都做。
如果只选择一个分支，另一个分支中的 `sorry` 可以保留。

证明传递性时可能会用到右消去律 `mul_right_cancel₀`：
若 `d ≠ 0`，为了证明 `x = y`，可以转而证明 `x * d = y * d`。
-/

/-!
### 分支 A：直接用 `Int` 构造有理数

请定义分母非零的整数对、其等价关系、对应的 `Setoid` 和商类型。
-/

def IntRatPair : Type := {p : Int × Int // p.2 ≠ 0}

def IntRatRel (p q : IntRatPair) : Prop :=
  p.1.1 * q.1.2 = q.1.1 * p.1.2

theorem IntRatRel_equiv : Equivalence IntRatRel := by
  constructor
  · intro x
    simp [IntRatRel]
  · intro x y
    simp [IntRatRel]
    omega
  · intro x y z hxy hyz
    rcases x with ⟨⟨a, b⟩, hb⟩
    rcases y with ⟨⟨c, d⟩, hd⟩
    rcases z with ⟨⟨e, f⟩, hf⟩
    dsimp [IntRatRel] at hxy hyz ⊢
    apply mul_right_cancel₀ hd
    calc
      a * f * d = a * d * f := by ring
      _ = c * b * f := by rw [hxy]
      _ = c * f * b := by ring
      _ = e * d * b := by rw [hyz]
      _ = e * b * d := by ring


def IntRatSetoid : Setoid IntRatPair where
  r := IntRatRel
  iseqv := IntRatRel_equiv

def IntRat : Type :=
  Quotient IntRatSetoid

/-!
### 分支 B：从 `TermIntAt σ` 构造有理数

请完成下面几步：

1. 定义项对在赋值 `σ` 下表示的 Lean 整数值 `termIntValRawAt σ`；
2. 证明这个解释尊重上一题中的等价关系，并由此定义
   `termIntValAt σ : TermIntAt σ → Int`；
3. 定义表示有理数的原始对象类型 `TermRatPairAt σ`，其中分母来自
   `TermIntAt σ` 且解释值非零；
4. 定义有理数等价关系 `TermRatRelAt σ`；
5. 证明它是等价关系，并定义 `TermRatSetoidAt σ`；
6. 定义有理数类型 `TermRatAt σ := Quotient (TermRatSetoidAt σ)`。
-/
-- 先在“代表元”层面解释整数：
-- 一个项对 `(t, u)` 被看成整数 `eval t - eval u`。
-- 这里叫 `Raw`，是因为输入还是原始代表元 `Term × Term`，
-- 还没有下降到商类型 `TermIntAt σ` 上。
def termIntValRawAt (σ : Nat → Nat) (p : Term × Term) : Int :=
  Int.ofNat (Term.eval p.1 σ) - Int.ofNat (Term.eval p.2 σ)

-- `respects` 的意思是“尊重等价关系”：
-- 如果两个代表元在 `TermIntRelAt σ` 下等价，
-- 那么它们解释成的 Lean 整数值也相同。
theorem termIntValRawAt_respects (σ : Nat → Nat) {p q : Term × Term}
    (h : TermIntRelAt σ p q) :
    termIntValRawAt σ p = termIntValRawAt σ q := by
  unfold termIntValRawAt
  unfold TermIntRelAt at h
  simp
  omega

-- 把上面的“代表元上的函数”下降到商类型上。
-- `Quotient.lift` 的作用就是：
-- 只要一个函数对等价代表元给出相同结果，
-- 它就可以变成定义在等价类上的函数。
def termIntValAt (σ : Nat → Nat) : TermIntAt σ → Int :=
  Quotient.lift (termIntValRawAt σ) (by
    intro p q h
    exact termIntValRawAt_respects σ h)

-- 有理数的“原始代表元”类型：
-- 分子和分母都来自前面构造出的整数类型 `TermIntAt σ`，
-- 并且分母解释成 Lean 整数后不能是 0。
def TermRatPairAt (σ : Nat → Nat) : Type := {p : TermIntAt σ × TermIntAt σ // termIntValAt σ p.2 ≠ 0}

-- 有理数的等价关系：
-- 两个分数代表元表示同一个有理数，当且仅当交叉相乘相等。
def TermRatRelAt (σ : Nat → Nat) (p q : TermRatPairAt σ) : Prop :=
  termIntValAt σ p.1.1 * termIntValAt σ q.1.2 = termIntValAt σ q.1.1 * termIntValAt σ p.1.2

-- 证明上面的“同分数”关系真的是等价关系。
theorem TermRatRelAt_equiv (σ : Nat → Nat) :
    Equivalence (TermRatRelAt σ) := by
  constructor
  · intro x
    unfold TermRatRelAt
    simp
  · intro x y
    unfold TermRatRelAt
    omega
  · rintro ⟨⟨a, b⟩, hb⟩ ⟨⟨c, d⟩, hd⟩ ⟨⟨e, f⟩, hf⟩ hxy hyz
    dsimp [TermRatRelAt] at hxy hyz ⊢
    apply mul_right_cancel₀ hd
    calc
      termIntValAt σ a * termIntValAt σ f * termIntValAt σ d
          = termIntValAt σ a * termIntValAt σ d * termIntValAt σ f := by ring
      _ = termIntValAt σ c * termIntValAt σ b * termIntValAt σ f := by rw [hxy]
      _ = termIntValAt σ c * termIntValAt σ f * termIntValAt σ b := by ring
      _ = termIntValAt σ e * termIntValAt σ d * termIntValAt σ b := by rw [hyz]
      _ = termIntValAt σ e * termIntValAt σ b * termIntValAt σ d := by ring

-- 把“有理数代表元 + 等价关系”打包成一个 `Setoid`。
def TermRatSetoidAt (σ : Nat → Nat) : Setoid (TermRatPairAt σ) where
  r := TermRatRelAt σ
  iseqv := TermRatRelAt_equiv σ

-- 最终的有理数类型：把代表元按等价关系商掉得到真正的对象。
def TermRatAt (σ : Nat → Nat) : Type :=
  Quotient (TermRatSetoidAt σ)

end

end HW11
