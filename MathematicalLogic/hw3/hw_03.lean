import Mathlib
inductive WFF : Type
  | p_atm : String → WFF
  | p_not : WFF → WFF
  | p_and : WFF → WFF → WFF
  | p_or  : WFF → WFF → WFF
  | p_imp : WFF → WFF → WFF
  | p_iff : WFF → WFF → WFF

open WFF


/-1.1 递归定义函数 size(φ) ,表示公式中构造子的总数（包括原子命题和所有连接词）-/
def WFF_size : WFF → Nat
  | p_atm _   => 1
  | p_not φ   => WFF_size φ + 1
  | p_and φ ψ => WFF_size φ + WFF_size ψ + 1
  | p_or  φ ψ => WFF_size φ + WFF_size ψ + 1
  | p_imp φ ψ => WFF_size φ + WFF_size ψ + 1
  | p_iff φ ψ => WFF_size φ + WFF_size ψ + 1

/-1.2 证明：对任意公式φ，都有 size(φ) ≥ 1-/
theorem WFF_size_pos :
  ∀ f : WFF, WFF_size f ≥ 1 := by
  intro f
  induction f
  case p_atm _ =>
    have result := Nat.le_refl 1
    exact result
  case p_not φ ih=>
    have h_zero := Nat.zero_le (WFF_size φ)
    have result := Nat.add_le_add_right h_zero 1
    exact result
  case p_and φ ψ ih_φ ih_ψ =>
    have h_zero_le_sum := Nat.zero_le (WFF_size φ + WFF_size ψ)
    have result := Nat.succ_le_succ h_zero_le_sum
    exact result
  case p_or φ ψ ih_φ ih_ψ =>
    have h_zero_le_sum := Nat.zero_le (WFF_size φ + WFF_size ψ)
    have result := Nat.succ_le_succ h_zero_le_sum
    exact result
  case p_imp φ ψ ih_φ ih_ψ =>
    have h_zero_le_sum := Nat.zero_le (WFF_size φ + WFF_size ψ)
    have result := Nat.succ_le_succ h_zero_le_sum
    exact result
  case p_iff φ ψ ih_φ ih_ψ =>
    have h_zero_le_sum := Nat.zero_le (WFF_size φ + WFF_size ψ)
    have result := Nat.succ_le_succ h_zero_le_sum
    exact result

/-2.1 递归定义函数num_not(φ)，表示公式中not出现的个数-/
def WFF_num_not : WFF → Nat
  | p_atm _   => 0
  | p_not φ   => WFF_num_not φ + 1
  | p_and φ ψ => WFF_num_not φ + WFF_num_not ψ
  | p_or  φ ψ => WFF_num_not φ + WFF_num_not ψ
  | p_imp φ ψ => WFF_num_not φ + WFF_num_not ψ
  | p_iff φ ψ => WFF_num_not φ + WFF_num_not ψ

/-2.2 证明：对任意公式φ，都有num_not(φ) ≤ size(φ)-/
theorem WFF_num_not_le_size :
  ∀ f : WFF, WFF_num_not f ≤ WFF_size f := by
  intro f
  induction f
  case p_atm _ =>
    have result := Nat.zero_le 1
    exact result
  case p_not φ ih =>
    have result := Nat.succ_le_succ ih
    exact result
  case p_and φ ψ ih_φ ih_ψ =>
    have h_sum := Nat.add_le_add ih_φ ih_ψ
    have h_one := Nat.zero_le 1
    have result := Nat.add_le_add h_sum h_one
    exact result
  case p_or φ ψ ih_φ ih_ψ =>
    have h_sum := Nat.add_le_add ih_φ ih_ψ
    have h_one := Nat.zero_le 1
    have result := Nat.add_le_add h_sum h_one
    exact result
  case p_imp φ ψ ih_φ ih_ψ =>
    have h_sum := Nat.add_le_add ih_φ ih_ψ
    have h_one := Nat.zero_le 1
    have result := Nat.add_le_add h_sum h_one
    exact result
  case p_iff φ ψ ih_φ ih_ψ =>
    have h_sum := Nat.add_le_add ih_φ ih_ψ
    have h_one := Nat.zero_le 1
    have result := Nat.add_le_add h_sum h_one
    exact result

/-3.1 递归定义函数
（1）num_atom(φ)，表示公式中原子命题的个数
（2）num_binary(φ)，表示公式中所有二元连接词的个数-/
def WFF_num_atom : WFF → Nat
  | p_atm _   => 1
  | p_not φ   => WFF_num_atom φ
  | p_and φ ψ => WFF_num_atom φ + WFF_num_atom ψ
  | p_or  φ ψ => WFF_num_atom φ + WFF_num_atom ψ
  | p_imp φ ψ => WFF_num_atom φ + WFF_num_atom ψ
  | p_iff φ ψ => WFF_num_atom φ + WFF_num_atom ψ

def WFF_num_binary : WFF → Nat
  | p_atm _   => 0
  | p_not φ   => WFF_num_binary φ
  | p_and φ ψ => WFF_num_binary φ + WFF_num_binary ψ + 1
  | p_or  φ ψ => WFF_num_binary φ + WFF_num_binary ψ + 1
  | p_imp φ ψ => WFF_num_binary φ + WFF_num_binary ψ + 1
  | p_iff φ ψ => WFF_num_binary φ + WFF_num_binary ψ + 1

/-3.2 证明：对任意公式φ，都有num_atom(φ)=num_binary(φ)+1-/
theorem WFF_atom_binary_relation :
  ∀ f : WFF, WFF_num_atom f = WFF_num_binary f + 1 := by
  intro f
  induction f
  case p_atm _ =>
    rfl
  case p_not φ ih_φ =>
    exact ih_φ
  case p_and φ ψ ih_φ ih_ψ =>
    have h_atom : WFF_num_atom (p_and φ ψ) = WFF_num_atom φ + WFF_num_atom ψ := by
      simp[WFF_num_atom]
    have h_bin : WFF_num_binary (p_and φ ψ) = WFF_num_binary φ + WFF_num_binary ψ + 1 := by
      simp[WFF_num_binary]
    have h_ih : WFF_num_atom φ + WFF_num_atom ψ = WFF_num_binary φ + 1 + WFF_num_binary ψ + 1 := by
      rw[ih_φ, ih_ψ]
      rfl
    have result : WFF_num_atom (p_and φ ψ) = WFF_num_binary (p_and φ ψ) + 1 := by
      rw[h_atom, h_bin]
      rw[h_ih]
      ring
    exact result
  case p_or φ ψ ih_φ ih_ψ =>
    have h_atom : WFF_num_atom (p_or φ ψ) = WFF_num_atom φ + WFF_num_atom ψ := by
      simp[WFF_num_atom]
    have h_bin : WFF_num_binary (p_or φ ψ) = WFF_num_binary φ + WFF_num_binary ψ + 1 := by
      simp[WFF_num_binary]
    have h_ih : WFF_num_atom φ + WFF_num_atom ψ = WFF_num_binary φ + 1 + WFF_num_binary ψ + 1 := by
      rw[ih_φ, ih_ψ]
      rfl
    have result : WFF_num_atom (p_or φ ψ) = WFF_num_binary (p_or φ ψ) + 1 := by
      rw[h_atom, h_bin]
      rw[h_ih]
      ring
    exact result
  case p_imp φ ψ ih_φ ih_ψ =>
    have h_atom : WFF_num_atom (p_imp φ ψ) = WFF_num_atom φ + WFF_num_atom ψ := by
      simp[WFF_num_atom]
    have h_bin : WFF_num_binary (p_imp φ ψ) = WFF_num_binary φ + WFF_num_binary ψ + 1 := by
      simp[WFF_num_binary]
    have h_ih : WFF_num_atom φ + WFF_num_atom ψ = WFF_num_binary φ + 1 + WFF_num_binary ψ + 1 := by
      rw[ih_φ, ih_ψ]
      rfl
    have result : WFF_num_atom (p_imp φ ψ) = WFF_num_binary (p_imp φ ψ) + 1 := by
      rw[h_atom, h_bin]
      rw[h_ih]
      ring
    exact result
  case p_iff φ ψ ih_φ ih_ψ =>
    have h_atom : WFF_num_atom (p_iff φ ψ) = WFF_num_atom φ + WFF_num_atom ψ := by
      simp[WFF_num_atom]
    have h_bin : WFF_num_binary (p_iff φ ψ) = WFF_num_binary φ + WFF_num_binary ψ + 1 := by
      simp[WFF_num_binary]
    have h_ih : WFF_num_atom φ + WFF_num_atom ψ = WFF_num_binary φ + 1 + WFF_num_binary ψ + 1 := by
      rw[ih_φ, ih_ψ]
      rfl
    have result : WFF_num_atom (p_iff φ ψ) = WFF_num_binary (p_iff φ ψ) + 1 := by
      rw[h_atom, h_bin]
      rw[h_ih]
      ring
    exact result

/-4.1 递归定义函数
（1）L(φ)，表示公式中左括号的个数
（2）R(φ)，表示公式中右括号的个数-/
def WFF_num_left_brackets : WFF → Nat
  | p_atm _   => 0
  | p_not φ   => WFF_num_left_brackets φ + 1
  | p_and φ ψ => WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1
  | p_or  φ ψ => WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1
  | p_imp φ ψ => WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1
  | p_iff φ ψ => WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1

def WFF_num_right_brackets : WFF → Nat
  | p_atm _   => 0
  | p_not φ   => WFF_num_right_brackets φ + 1
  | p_and φ ψ => WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1
  | p_or  φ ψ => WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1
  | p_imp φ ψ => WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1
  | p_iff φ ψ => WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1

/-4.2证明：对任意公式φ，都有L(φ)=R(φ)-/
theorem WFF_balance_of_brackets :
  ∀ f : WFF, WFF_num_left_brackets f = WFF_num_right_brackets f := by
  intro f
  induction f
  case p_atm _ =>
    simp[WFF_num_left_brackets]
    simp[WFF_num_right_brackets]
  case p_not φ ih_φ =>
    have h_left: WFF_num_left_brackets (p_not φ) = WFF_num_left_brackets φ + 1 :=by
      simp[WFF_num_left_brackets]
    have h_right: WFF_num_right_brackets (p_not φ) = WFF_num_right_brackets φ + 1 := by
      simp[WFF_num_right_brackets]
    have h_eq : WFF_num_right_brackets φ + 1 = WFF_num_left_brackets φ + 1 := by rw[ih_φ]
    have result : WFF_num_left_brackets (p_not φ) = WFF_num_right_brackets (p_not φ) := by
      rw[h_left, h_right]
      rw[h_eq]
    exact result
  case p_and φ ψ ih_φ ih_ψ =>
    have h_left: WFF_num_left_brackets (p_and φ ψ) = WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1 := by
      simp[WFF_num_left_brackets]
    have h_right: WFF_num_right_brackets (p_and φ ψ) = WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1 := by
      simp[WFF_num_right_brackets]
    have h_ih : WFF_num_left_brackets φ + WFF_num_left_brackets ψ = WFF_num_right_brackets φ +
    WFF_num_right_brackets ψ := by
      rw[ih_φ, ih_ψ]
    have result: WFF_num_left_brackets (p_and φ ψ) = WFF_num_right_brackets (p_and φ ψ) := by
      rw[h_left, h_right]
      rw[h_ih]
    exact result
  case p_or φ ψ ih_φ ih_ψ =>
    have h_left: WFF_num_left_brackets (p_or φ ψ) = WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1 := by
      simp[WFF_num_left_brackets]
    have h_right: WFF_num_right_brackets (p_or φ ψ) = WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1 := by
      simp[WFF_num_right_brackets]
    have h_ih : WFF_num_left_brackets φ + WFF_num_left_brackets ψ = WFF_num_right_brackets φ + WFF_num_right_brackets ψ := by
      rw[ih_φ, ih_ψ]
    have result: WFF_num_left_brackets (p_or φ ψ) = WFF_num_right_brackets (p_or φ ψ) := by
      rw[h_left, h_right]
      rw[h_ih]
    exact result
  case p_imp φ ψ ih_φ ih_ψ =>
    have h_left: WFF_num_left_brackets (p_imp φ ψ) = WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1 := by
      simp[WFF_num_left_brackets]
    have h_right: WFF_num_right_brackets (p_imp φ ψ) = WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1 := by
      simp[WFF_num_right_brackets]
    have h_ih : WFF_num_left_brackets φ + WFF_num_left_brackets ψ = WFF_num_right_brackets φ + WFF_num_right_brackets ψ := by
      rw[ih_φ, ih_ψ]
    have result: WFF_num_left_brackets (p_imp φ ψ) = WFF_num_right_brackets (p_imp φ ψ) := by
      rw[h_left, h_right]
      rw[h_ih]
    exact result
  case p_iff φ ψ ih_φ ih_ψ =>
    have h_left: WFF_num_left_brackets (p_iff φ ψ) = WFF_num_left_brackets φ + WFF_num_left_brackets ψ + 1 := by
      simp[WFF_num_left_brackets]
    have h_right: WFF_num_right_brackets (p_iff φ ψ) = WFF_num_right_brackets φ + WFF_num_right_brackets ψ + 1 := by
      simp[WFF_num_right_brackets]
    have h_ih : WFF_num_left_brackets φ + WFF_num_left_brackets ψ = WFF_num_right_brackets φ + WFF_num_right_brackets ψ := by
      rw[ih_φ, ih_ψ]
    have result: WFF_num_left_brackets (p_iff φ ψ) = WFF_num_right_brackets (p_iff φ ψ) := by
      rw[h_left, h_right]
      rw[h_ih]
    exact result
