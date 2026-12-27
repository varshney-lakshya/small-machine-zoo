/-
  4 状態 2 記号の表の符号（全類の覆いの部品）。**手書き**。

  符号は欄のリスト（定義は長さを問わない。4 状態 2 記号では 8 欄）。欄 i は状態 i / 2・記号 i % 2 の規則で、値 0 は「規則なし」、値 e ≥ 1 は
  e - 1 = 次状態 * 6 + 書く記号 * 3 + 向き（0 = 左、1 = とどまる、2 = 右）。

    * `look_tableOf` : 符号から作った表の表引きは、欄の値を読むのと同じ
    * `decOn_of_code` : 表 U の符号 `codeOf U σ as` から作った表の停止が判定できれば、U の停止も判定できる
      （規則の出発状態がすべて `as` にあり、書く記号が 0 か σ（σ ≠ 0）のとき）

  範囲: 定義と表引きの補題だけ。
-/
import URTMMeta.Transfer

namespace URTM.Cover
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

def dirOf (n : Nat) : Dir := if n = 0 then Dir.L else if n = 1 then Dir.Z else Dir.R

/-- 欄 i の値 e（1 以上）が表す規則。 -/
def entQ (i e : Nat) : Quint := ⟨i / 2, i % 2, (e - 1) % 6 / 3, dirOf ((e - 1) % 3), (e - 1) / 6⟩

/-- 欄 i から始まる符号の表。 -/
def tableFrom : Nat → List Nat → List Quint
  | _, [] => []
  | i, e :: es => if e = 0 then tableFrom (i + 1) es else entQ i e :: tableFrom (i + 1) es

/-- 符号の表。 -/
def tableOf (es : List Nat) : List Quint := tableFrom 0 es

theorem look_tableFrom : ∀ (es : List Nat) (i p s : Nat),
    look (tableFrom i es) p s =
      if s < 2 ∧ i ≤ 2 * p + s ∧ es.getD (2 * p + s - i) 0 ≠ 0 then
        some (rhs (entQ (2 * p + s) (es.getD (2 * p + s - i) 0))) else none
  | [], i, p, s => by simp [tableFrom, look]
  | e :: es, i, p, s => by
    have ih := look_tableFrom es (i + 1) p s
    have step : i + 1 ≤ 2 * p + s →
        (if s < 2 ∧ i + 1 ≤ 2 * p + s ∧ es.getD (2 * p + s - (i + 1)) 0 ≠ 0 then
          some (rhs (entQ (2 * p + s) (es.getD (2 * p + s - (i + 1)) 0))) else none) =
        (if s < 2 ∧ i ≤ 2 * p + s ∧ (e :: es).getD (2 * p + s - i) 0 ≠ 0 then
          some (rhs (entQ (2 * p + s) ((e :: es).getD (2 * p + s - i) 0))) else none) := by
      intro hA
      have hk : 2 * p + s - i = (2 * p + s - (i + 1)) + 1 := by omega
      rw [hk, List.getD_cons_succ]
      have h1 : i ≤ 2 * p + s := by omega
      simp [hA, h1]
    by_cases he : e = 0
    · have e1 : tableFrom i (e :: es) = tableFrom (i + 1) es := by simp [tableFrom, he]
      rw [e1, ih]
      by_cases hA : i + 1 ≤ 2 * p + s
      · exact step hA
      · have n1 : ¬ (s < 2 ∧ i + 1 ≤ 2 * p + s ∧ es.getD (2 * p + s - (i + 1)) 0 ≠ 0) :=
          fun h => hA h.2.1
        have n2 : ¬ (s < 2 ∧ i ≤ 2 * p + s ∧ (e :: es).getD (2 * p + s - i) 0 ≠ 0) := by
          rintro ⟨_, h2, h3⟩
          have h0 : 2 * p + s - i = 0 := by omega
          rw [h0, List.getD_cons_zero] at h3
          exact h3 he
        rw [if_neg n1, if_neg n2]
    · have e1 : tableFrom i (e :: es) = entQ i e :: tableFrom (i + 1) es := by
        simp [tableFrom, he]
      rw [e1]
      by_cases hC : i / 2 = p ∧ i % 2 = s
      · have hi : 2 * p + s = i := by omega
        have h0 : 2 * p + s - i = 0 := by omega
        have e2 : look (entQ i e :: tableFrom (i + 1) es) p s = some (rhs (entQ i e)) := by
          show (if (entQ i e).p = p ∧ (entQ i e).s = s then some (rhs (entQ i e))
            else look (tableFrom (i + 1) es) p s) = _
          exact if_pos hC
        have hc : s < 2 ∧ i ≤ i ∧ e ≠ 0 := ⟨by omega, Nat.le_refl i, he⟩
        rw [e2, h0, List.getD_cons_zero, hi, if_pos hc]
      · have e2 : look (entQ i e :: tableFrom (i + 1) es) p s =
            look (tableFrom (i + 1) es) p s := by
          show (if (entQ i e).p = p ∧ (entQ i e).s = s then some (rhs (entQ i e))
            else look (tableFrom (i + 1) es) p s) = _
          exact if_neg hC
        rw [e2, ih]
        by_cases hA : i + 1 ≤ 2 * p + s
        · exact step hA
        · have n1 : ¬ (s < 2 ∧ i + 1 ≤ 2 * p + s ∧ es.getD (2 * p + s - (i + 1)) 0 ≠ 0) :=
            fun h => hA h.2.1
          have n2 : ¬ (s < 2 ∧ i ≤ 2 * p + s ∧ (e :: es).getD (2 * p + s - i) 0 ≠ 0) := by
            rintro ⟨h1, h2, _⟩
            exact hC (by omega)
          rw [if_neg n1, if_neg n2]

/-- **符号の表の表引き**: 欄 2p + s の値を読むのと同じ。 -/
theorem look_tableOf (es : List Nat) (p s : Nat) :
    look (tableOf es) p s =
      if s < 2 ∧ es.getD (2 * p + s) 0 ≠ 0 then
        some (rhs (entQ (2 * p + s) (es.getD (2 * p + s) 0))) else none := by
  have h := look_tableFrom es 0 p s
  simpa [tableOf] using h

/-! ## 任意の状態名の表の符号 -/

/-- リストの中の位置（無ければ長さ）。 -/
def idx : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, q => if a = q then 0 else idx as q + 1

theorem idx_lt_of_mem : ∀ (as : List Nat) (q : Nat), q ∈ as → idx as q < as.length
  | [], _, h => by cases h
  | a :: as, q, h => by
    show (if a = q then 0 else idx as q + 1) < as.length + 1
    by_cases e : a = q
    · rw [if_pos e]; omega
    · rw [if_neg e]
      have hq : q ∈ as := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      have := idx_lt_of_mem as q hq
      omega

theorem idx_of_not_mem : ∀ (as : List Nat) (q : Nat), q ∉ as → idx as q = as.length
  | [], _, _ => rfl
  | a :: as, q, h => by
    show (if a = q then 0 else idx as q + 1) = as.length + 1
    have e : a ≠ q := fun e => h (e ▸ List.mem_cons_self)
    have hq : q ∉ as := fun hq => h (List.mem_cons_of_mem a hq)
    rw [if_neg e, idx_of_not_mem as q hq]

theorem getD_idx : ∀ (as : List Nat) (q : Nat), q ∈ as → as.getD (idx as q) 0 = q
  | [], _, h => by cases h
  | a :: as, q, h => by
    show (a :: as).getD (if a = q then 0 else idx as q + 1) 0 = q
    by_cases e : a = q
    · rw [if_pos e, List.getD_cons_zero]; exact e
    · rw [if_neg e, List.getD_cons_succ]
      have hq : q ∈ as := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      exact getD_idx as q hq

theorem idx_primrec : ∀ as : List Nat, Primrec (idx as)
  | [] => (Primrec.const 0).of_eq fun _ => rfl
  | a :: as =>
    (Primrec.ite (Primrec.eq.comp (Primrec.const a) Primrec.id) (Primrec.const 0)
      (Primrec.succ.comp (idx_primrec as))).of_eq fun _ => rfl

theorem bit_primrec : Primrec bit :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
    (Primrec.const 1)).of_eq fun _ => rfl

/-- g i, g (i + 1), …, g (i + n - 1) のリスト。 -/
def listFrom (g : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i => g i :: listFrom g n (i + 1)

theorem getD_listFrom (g : Nat → Nat) :
    ∀ (n i j : Nat), (listFrom g n i).getD j 0 = if j < n then g (i + j) else 0
  | 0, i, j => by simp [listFrom]
  | n + 1, i, 0 => by simp [listFrom]
  | n + 1, i, j + 1 => by
    show (g i :: listFrom g n (i + 1)).getD (j + 1) 0 = _
    rw [List.getD_cons_succ, getD_listFrom g n (i + 1) j]
    have e : i + 1 + j = i + (j + 1) := by omega
    by_cases h : j < n
    · have h' : j + 1 < n + 1 := by omega
      rw [if_pos h, if_pos h', e]
    · have h' : ¬ (j + 1 < n + 1) := by omega
      rw [if_neg h, if_neg h']

/-- 規則の右辺の符号（0 は「規則なし」）。状態は `as` の中の位置で呼ぶ。 -/
def encO (as : List Nat) : Option (Nat × Nat × Nat) → Nat
  | none => 0
  | some o => 1 + idx as o.2.2 * 6 + bit o.1 * 3 + o.2.1

def symOf (σ s : Nat) : Nat := if s = 0 then 0 else σ

/-- 表 U（状態は `as` の順に 0, 1, … と呼ぶ。記号は 0 と σ）の符号。 -/
def codeOf (U : List Quint) (σ : Nat) (as : List Nat) : List Nat :=
  listFrom (fun i => encO as (look U (as.getD (i / 2) 0) (symOf σ (i % 2)))) (2 * as.length) 0

theorem dnum_dirOf {d : Nat} (h : d < 3) : dnum (dirOf d) = d := by
  match d, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem look_none_of_src {U : List Quint} {q : Nat} (h : ∀ r ∈ U, r.p ≠ q) (s : Nat) :
    look U q s = none := by
  induction U with
  | nil => rfl
  | cons r U ih =>
    show (if r.p = q ∧ r.s = s then some (rhs r) else look U q s) = none
    have hr : ¬ (r.p = q ∧ r.s = s) := fun e => h r List.mem_cons_self e.1
    rw [if_neg hr]
    exact ih fun r' hr' => h r' (List.mem_cons_of_mem r hr')

theorem look_dir_lt {U : List Quint} {q s : Nat} {o : Nat × Nat × Nat} (h : look U q s = some o) :
    o.2.1 < 3 := by
  rw [look_eq] at h
  cases hf : find? U q s with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    show dnum r.d < 3
    cases r.d <;> decide

theorem mem_tableFrom : ∀ (es : List Nat) (i : Nat) (r : Quint), r ∈ tableFrom i es →
    ∃ j e, r = entQ j e
  | [], _, _, h => by cases h
  | e :: es, i, r, h => by
    by_cases he : e = 0
    · have e1 : tableFrom i (e :: es) = tableFrom (i + 1) es := by simp [tableFrom, he]
      rw [e1] at h
      exact mem_tableFrom es (i + 1) r h
    · have e1 : tableFrom i (e :: es) = entQ i e :: tableFrom (i + 1) es := by
        simp [tableFrom, he]
      rw [e1] at h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨i, e, h⟩
      · exact mem_tableFrom es (i + 1) r h

/-- **符号への移送**: 規則の出発状態がすべて `as` にある表 U（記号は 0 と σ ≠ 0）について、符号から作った表の停止が
    2 記号の ID の上で判定できれば、U の停止も判定できる。 -/
theorem decOn_of_code {U : List Quint} {σ : Nat} {as : List Nat} (hσ : σ ≠ 0)
    (hsrc : ∀ r ∈ U, r.p ∈ as) (ht : ∀ r ∈ U, r.t = 0 ∨ r.t = σ)
    (h : DecOn 1 (tableOf (codeOf U σ as))) : DecOn σ U := by
  have hb0 : bit 0 = 0 := rfl
  have hbσ : bit σ = 1 := by unfold bit; rw [if_neg hσ]
  refine Transfer.decOn_rename (idx as) bit (idx_primrec as) bit_primrec hb0 hbσ ht ?_ ?_ h
  · intro r hr
    obtain ⟨j, e, rfl⟩ := mem_tableFrom _ 0 r hr
    show (e - 1) % 6 / 3 = 0 ∨ (e - 1) % 6 / 3 = 1
    omega
  · intro q s hs
    have hbs : bit s < 2 := bit_lt s
    have hsym : symOf σ (bit s) = s := by
      rcases hs with e | e
      · rw [e]; rfl
      · rw [e, hbσ]; unfold symOf; rw [if_neg (by decide)]
    rw [look_tableOf]
    by_cases hq : q ∈ as
    · have hi := idx_lt_of_mem as q hq
      have hlt : 2 * idx as q + bit s < 2 * as.length := by omega
      have hd : (2 * idx as q + bit s) / 2 = idx as q := by omega
      have hm : (2 * idx as q + bit s) % 2 = bit s := by omega
      have hent : (codeOf U σ as).getD (2 * idx as q + bit s) 0 = encO as (look U q s) := by
        unfold codeOf
        rw [getD_listFrom, if_pos hlt]
        show encO as (look U (as.getD ((0 + (2 * idx as q + bit s)) / 2) 0)
          (symOf σ ((0 + (2 * idx as q + bit s)) % 2))) = _
        rw [Nat.zero_add, hd, hm, getD_idx as q hq, hsym]
      rw [hent]
      cases hl : look U q s with
      | none =>
        have n1 : ¬ (bit s < 2 ∧ encO as none ≠ 0) := fun e => e.2 rfl
        rw [if_neg n1]
        rfl
      | some o =>
        obtain ⟨t, d, q'⟩ := o
        have hdl : d < 3 := look_dir_lt hl
        have hbt : bit t < 2 := bit_lt t
        have he : encO as (some (t, d, q')) = 1 + idx as q' * 6 + bit t * 3 + d := rfl
        have p1 : bit s < 2 ∧ encO as (some (t, d, q')) ≠ 0 := ⟨hbs, by rw [he]; omega⟩
        rw [if_pos p1, he]
        have a1 : (1 + idx as q' * 6 + bit t * 3 + d - 1) % 6 / 3 = bit t := by omega
        have a2 : (1 + idx as q' * 6 + bit t * 3 + d - 1) % 3 = d := by omega
        have a3 : (1 + idx as q' * 6 + bit t * 3 + d - 1) / 6 = idx as q' := by omega
        show some ((1 + idx as q' * 6 + bit t * 3 + d - 1) % 6 / 3,
            dnum (dirOf ((1 + idx as q' * 6 + bit t * 3 + d - 1) % 3)),
            (1 + idx as q' * 6 + bit t * 3 + d - 1) / 6) = some (bit t, d, idx as q')
        rw [a1, a2, a3, dnum_dirOf hdl]
    · have hi := idx_of_not_mem as q hq
      have hge : ¬ (2 * idx as q + bit s < 2 * as.length) := by omega
      have hent : (codeOf U σ as).getD (2 * idx as q + bit s) 0 = 0 := by
        unfold codeOf
        rw [getD_listFrom, if_neg hge]
      have n1 : ¬ (bit s < 2 ∧ (codeOf U σ as).getD (2 * idx as q + bit s) 0 ≠ 0) :=
        fun e => e.2 hent
      have hno : ∀ r ∈ U, r.p ≠ q := by
        intro r hr e
        have hm := hsrc r hr
        rw [e] at hm
        exact hq hm
      rw [if_neg n1, look_none_of_src hno s]
      rfl

end URTM.Cover

#print axioms URTM.Cover.look_tableOf
#print axioms URTM.Cover.decOn_of_code
