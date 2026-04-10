inductive WFF : Type
  | p_atm : String → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or  : WFF → WFF → WFF
  | p_imp : WFF → WFF → WFF
  | p_iff : WFF → WFF → WFF

open WFF

/-1.1 递归定义 num_binary(φ)：公式中二元联结词 (∧, ∨, →, ↔) 出现的次数-/
def num_binary : WFF → Nat
  | p_atm _   => 0
  | p_not φ   => num_binary φ
  | p_and φ ψ => num_binary φ + num_binary ψ + 1
  | p_or  φ ψ => num_binary φ + num_binary ψ + 1
  | p_imp φ ψ => num_binary φ + num_binary ψ + 1
  | p_iff φ ψ => num_binary φ + num_binary ψ + 1

/-
1.2 递归定义 num_sentence(φ)：公式中命题符号（原子命题）出现的次数
    注意：同一个命题符号多次出现应计算多次
    例如：若 α = (A → (¬ A))，则 num_binary α = 1, num_sentence α = 2
-/
def num_sentence : WFF → Nat
  | p_atm _   => 1
  | p_not φ   => num_sentence φ
  | p_and φ ψ => num_sentence φ + num_sentence ψ
  | p_or  φ ψ => num_sentence φ + num_sentence ψ
  | p_imp φ ψ => num_sentence φ + num_sentence ψ
  | p_iff φ ψ => num_sentence φ + num_sentence ψ

/-
1.3 证明：对任意公式 α，num_sentence α = num_binary α + 1
    即：命题符号出现次数 = 二元联结词出现次数 + 1
-/
theorem sentence_eq_binary_plus_one :
  ∀ α : WFF, num_sentence α = num_binary α + 1 := by
  intro g
  induction g with
  | p_atm _ =>
    unfold num_binary
    unfold num_sentence
    rfl
  | p_not φ ih_φ =>
    unfold num_binary
    unfold num_sentence
    rewrite [ih_φ]
    rfl
  | p_and φ ψ ih_φ ih_ψ
  | p_or φ ψ ih_φ ih_ψ
  | p_imp φ ψ ih_φ ih_ψ
  | p_iff φ ψ ih_φ ih_ψ =>
    unfold num_binary
    unfold num_sentence
    rewrite [ih_φ, ih_ψ]
    omega

/-
2.1 递归定义 symbolLength(φ)：公式作为符号串的长度（符号总数）
    约定：每个原子命题算 1 个符号，¬ 算 1 个符号，二元联结词算 1 个符号，每个括号算 1 个符号。
    例如：p_atm "A" 对应串 "A"，长度为 1
    p_not φ  对应串 "(¬ φ)"，长度为 symbolLength φ + 3
    p_and φ ψ 对应串 "(φ ∧ ψ)"，长度为 symbolLength φ + symbolLength ψ + 3
-/
def symbolLength : WFF → Nat
  | p_atm _   => 1
  | p_not φ   => symbolLength φ + 3
  | p_and φ ψ => symbolLength φ + symbolLength ψ + 3
  | p_or  φ ψ => symbolLength φ + symbolLength ψ + 3
  | p_imp φ ψ => symbolLength φ + symbolLength ψ + 3
  | p_iff φ ψ => symbolLength φ + symbolLength ψ + 3

/-
2.2 证明：若 α 不含 ¬，则 symbolLength α 为奇数。
    提示：为简化证明和方便后面的证明，可证明更强的结论：对任意不含 ¬ 的公式 α，存在 k 使得 symbolLength α = 4 * k + 1
-/

def has_no_not : WFF → Prop
  | p_atm _   => True
  | p_not _   => False
  | p_and φ ψ => has_no_not φ ∧ has_no_not ψ
  | p_or  φ ψ => has_no_not φ ∧ has_no_not ψ
  | p_imp φ ψ => has_no_not φ ∧ has_no_not ψ
  | p_iff φ ψ => has_no_not φ ∧ has_no_not ψ

theorem symbolLength_eq_4k_add_1 :
  ∀ α : WFF, has_no_not α → ∃ k : Nat, symbolLength α = 4 * k + 1 := by
  intro α
  induction α with
  | p_atm _ =>
    intro h
    exists 0
  | p_not φ ih_φ =>
    intro h
    cases h
  | p_and φ ψ ih_φ ih_ψ
  | p_or φ ψ ih_φ ih_ψ
  | p_imp φ ψ ih_φ ih_ψ
  | p_iff φ ψ ih_φ ih_ψ =>
    intro ⟨ h_φ, h_ψ ⟩
    obtain ⟨ k₁, hk₁ ⟩ := ih_φ h_φ
    obtain ⟨k₁, hk₁⟩ := ih_φ h_φ
    obtain ⟨k₂, hk₂⟩ := ih_ψ h_ψ
    exists k₁ + k₂ + 1
    dsimp [symbolLength]
    rewrite [hk₁, hk₂]
    omega

theorem symbolLength_no_not_odd :
  ∀ α : WFF, has_no_not α → symbolLength α % 2 = 1 := by
  intro α h
  obtain ⟨k, hk⟩ := symbolLength_eq_4k_add_1 α h
  rw [hk]
  omega
/-
2.3 证明：若 α 不含 ¬，则命题符号出现次数 > symbolLength α / 4
    即 4 * num_sentence α > symbolLength α
    提示：证明若 symbolLength α = 4 * k + 1，则 num_sentence α = k + 1
-/

-- 证明 num_sentence 恒大于 1， 对于任意 α 都成立。用于辅助证明下面的结论
theorem num_sentence_pos : ∀ α : WFF, num_sentence α ≥ 1 := by
  intro α
  induction α with
  | p_atm _
  | p_not φ
  | p_and φ ψ ih_φ ih_ψ
  | p_or φ ψ ih_φ ih_ψ
  | p_imp φ ψ ih_φ ih_ψ
  | p_iff φ ψ ih_φ ih_ψ =>
    dsimp [num_sentence]
    omega

-- 证明若 symbolLength α = 4 * k + 1，则 num_sentence α = k + 1
theorem link_between_symbolLength_num_sentence:
  ∀ α : WFF, has_no_not α → symbolLength α = 4 * (num_sentence α - 1) + 1 := by
  intro α
  induction α with
  | p_atm _ => simp [symbolLength, num_sentence]
  | p_not φ ih_φ => intro h; cases h
  | p_and φ ψ ih_φ ih_ψ
  | p_or  φ ψ ih_φ ih_ψ
  | p_imp φ ψ ih_φ ih_ψ
  | p_iff φ ψ ih_φ ih_ψ =>
    intro ⟨h_φ, h_ψ⟩
    dsimp [symbolLength, num_sentence]
    rw [ih_φ h_φ, ih_ψ h_ψ]
    have := num_sentence_pos φ
    have := num_sentence_pos ψ
    omega

theorem more_than_quarter_sentence :
  ∀ α : WFF, has_no_not α → 4 * num_sentence α > symbolLength α := by
  intro α h
  have h1 := link_between_symbolLength_num_sentence α h
  have h2 := num_sentence_pos α
  omega

/-
 3.0 目标：实现核心判定器 isTautology：判断一个公式是否为重言式
     思路：首先收集公式中所有原子命题的名字，生成所有可能的真值表赋值，然后对每种赋值计算公式的真值，最后检查是否所有赋值下公式都为真。
-/

-- 3.1 实现辅助函数 getVars：收集公式中所有原子命题的名字并去重
def getVars : WFF → List String
  | WFF.p_atm s   => [s]
  | WFF.p_not p   => getVars p
  | WFF.p_and p q => (getVars p ++ getVars q).eraseDups
  | WFF.p_or  p q => (getVars p ++ getVars q).eraseDups
  | WFF.p_imp p q => (getVars p ++ getVars q).eraseDups
  | WFF.p_iff p q => (getVars p ++ getVars q).eraseDups

-- 3.2 实现辅助函数 lookup：在赋值环境中查找变量的值
def lookup (env : List (String × Bool)) (s : String) : Bool :=
  match env with
| [] => false
| (key, value) :: rest =>
    if key = s then value else lookup rest s

-- 3.3 实现辅助函数 evaluate：根据赋值环境计算公式的真值
def evaluate (env : List (String × Bool)) : WFF → Bool
  | WFF.p_atm s   => lookup env s
  | WFF.p_not p   => !(evaluate env p)
  | WFF.p_and p q => (evaluate env p) && (evaluate env q)
  | WFF.p_or  p q => (evaluate env p) || (evaluate env q)
  | WFF.p_imp p q => !(evaluate env p) || (evaluate env q)
  | WFF.p_iff p q => (evaluate env p) == (evaluate env q)

-- 3.4 实现辅助函数 generateEnvironments：生成所有可能的真值表赋值
/-
给定 n 个变量，生成 2ⁿ  种赋值组合。
通过递归来实现：如果列表为空，只有一种空组合；
如果加入一个新变量 x，就把已有的每种组合分别复制两份，一份配上 (x, true)，另一份配上 (x, false)。
-/

def generateEnvironments : List String → List (List (String × Bool))
  | [] => [[]]
  | s :: ss =>
    let rest := generateEnvironments ss
    (rest.map (fun env => (s, true) :: env)) ++ (rest.map (fun env => (s, false) :: env))

-- 3.5 组装核心判定器
def isTautology (f : WFF) : Bool :=
  let vars := getVars f
  let envs := generateEnvironments vars
  envs.all (fun env => evaluate env f)

/-3.6 用 #eval 验证以下重言式（结果应全部为 true）-/

def A : WFF := p_atm "A"
def B : WFF := p_atm "B"
def C : WFF := p_atm "C"

-- (a) 排中律: A ∨ (¬ A)
#eval isTautology (p_or A (p_not A))

-- (b) 矛盾律: ¬(A ∧ (¬ A))
#eval isTautology (p_not (p_and A (p_not A)))

-- (c) 蕴涵自反: A → A
#eval isTautology (p_imp A A)

-- (d) De Morgan 1: (¬(A ∧ B)) ↔ ((¬ A) ∨ (¬ B))
#eval isTautology (p_iff (p_not (p_and A B)) (p_or (p_not A) (p_not B)))

-- (e) De Morgan 2: (¬(A ∨ B)) ↔ ((¬ A) ∧ (¬ B))
#eval isTautology (p_iff (p_not (p_or A B)) (p_and (p_not A) (p_not B)))

-- (f) 逆否命题: (A → B) ↔ ((¬ B) → (¬ A))
#eval isTautology (p_iff (p_imp A B) (p_imp (p_not B) (p_not A)))

-- (g) 输出律 (Exportation): ((A ∧ B) → C) ↔ (A → (B → C))
#eval isTautology (p_iff (p_imp (p_and A B) C) (p_imp A (p_imp B C)))

-- (h) 双重否定: (¬(¬ A)) ↔ A
#eval isTautology (p_iff (p_not (p_not A)) A)

-- (i) 验证一个非重言式（结果应为 false）
#eval isTautology (p_imp A B)
