/-
  状態の付け替えの、符号への作用（全類の覆いの部品）。**手書き**。

  f は状態の付け替え、g はその逆。`act f g es` は、新しい状態 f q の欄に、古い状態 q の欄（行き先を f で写したもの）を置く。

    * `decOn_act` : 付け替えた符号の表の停止が判定できれば、元の符号の表の停止も判定できる
    * `act_comp`  : 作用の合成

  範囲: 一般の補題だけ。24 個の並べ替えの列挙や、軌道の最小元はここでは扱わない。
-/
import URTMMeta.Code42

namespace URTM.Cover
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 欄の値の付け替え: 行き先の状態を f で写す（0 = 規則なし はそのまま）。 -/
def renE (f : Nat → Nat) (e : Nat) : Nat :=
  if e = 0 then 0 else 1 + f ((e - 1) / 6) * 6 + (e - 1) % 6

/-- 符号への作用（8 欄）。 -/
def act (f g : Nat → Nat) (es : List Nat) : List Nat :=
  listFrom (fun i => renE f (es.getD (2 * g (i / 2) + i % 2) 0)) 8 0

theorem getD_ge : ∀ (l : List Nat) (n : Nat), l.length ≤ n → l.getD n 0 = 0
  | [], _, _ => rfl
  | _ :: l, 0, h => absurd h (by simp)
  | _ :: l, n + 1, h => by
    rw [List.getD_cons_succ]
    exact getD_ge l n (Nat.le_of_succ_le_succ h)

theorem act_getD (f g : Nat → Nat) (es : List Nat) (j : Nat) :
    (act f g es).getD j 0 = if j < 8 then renE f (es.getD (2 * g (j / 2) + j % 2) 0) else 0 := by
  unfold act
  rw [getD_listFrom]
  simp only [Nat.zero_add]

theorem renE_ne {f : Nat → Nat} {e : Nat} (he : e ≠ 0) :
    renE f e = 1 + f ((e - 1) / 6) * 6 + (e - 1) % 6 := by
  unfold renE
  rw [if_neg he]

theorem renE_comp (f f0 : Nat → Nat) (e : Nat) :
    renE f (renE f0 e) = renE (fun x => f (f0 x)) e := by
  by_cases he : e = 0
  · subst he
    rfl
  · rw [renE_ne (f := f0) he, renE_ne (f := fun x => f (f0 x)) he]
    have hne : 1 + f0 ((e - 1) / 6) * 6 + (e - 1) % 6 ≠ 0 := by omega
    rw [renE_ne hne]
    have a1 : (1 + f0 ((e - 1) / 6) * 6 + (e - 1) % 6 - 1) / 6 = f0 ((e - 1) / 6) := by omega
    have a2 : (1 + f0 ((e - 1) / 6) * 6 + (e - 1) % 6 - 1) % 6 = (e - 1) % 6 := by omega
    rw [a1, a2]

theorem listFrom_congr {g1 g2 : Nat → Nat} : ∀ (n i : Nat),
    (∀ j, j < n → g1 (i + j) = g2 (i + j)) → listFrom g1 n i = listFrom g2 n i
  | 0, _, _ => rfl
  | n + 1, i, h => by
    show g1 i :: listFrom g1 n (i + 1) = g2 i :: listFrom g2 n (i + 1)
    have h0 := h 0 (Nat.succ_pos n)
    rw [Nat.add_zero] at h0
    have ih : listFrom g1 n (i + 1) = listFrom g2 n (i + 1) :=
      listFrom_congr n (i + 1) (fun j hj => by
        have e := h (j + 1) (Nat.succ_lt_succ hj)
        have ej : i + 1 + j = i + (j + 1) := by omega
        rw [ej]
        exact e)
    rw [h0, ih]

/-- **作用の合成**（g が 4 未満を 4 未満へ写すとき）。 -/
theorem act_comp (f g f0 g0 : Nat → Nat) (hg : ∀ q, q < 4 → g q < 4) (es : List Nat) :
    act f g (act f0 g0 es) = act (fun x => f (f0 x)) (fun x => g0 (g x)) es := by
  unfold act
  apply listFrom_congr
  intro j hj
  rw [Nat.zero_add]
  have hq := hg (j / 2) (by omega)
  have e1 := act_getD f0 g0 es (2 * g (j / 2) + j % 2)
  unfold act at e1
  have hlt : 2 * g (j / 2) + j % 2 < 8 := by omega
  have hd : (2 * g (j / 2) + j % 2) / 2 = g (j / 2) := by omega
  have hm : (2 * g (j / 2) + j % 2) % 2 = j % 2 := by omega
  rw [if_pos hlt, hd, hm] at e1
  show renE f ((listFrom (fun i => renE f0 (es.getD (2 * g0 (i / 2) + i % 2) 0)) 8 0).getD
      (2 * g (j / 2) + j % 2) 0) = renE (fun x => f (f0 x)) (es.getD (2 * g0 (g (j / 2)) + j % 2) 0)
  rw [e1, renE_comp]

/-- **付け替えた符号への移送**: f が 4 未満の状態を 4 未満へ写し、g がその逆で、4 以上は 4 以上へ写るとき。 -/
theorem decOn_act {f g : Nat → Nat} (hf : Primrec f)
    (hfg : ∀ q, q < 4 → f q < 4 ∧ g (f q) = q) (hbig : ∀ q, 4 ≤ q → 4 ≤ f q)
    {es : List Nat} (hlen : es.length = 8) (h : DecOn 1 (tableOf (act f g es))) :
    DecOn 1 (tableOf es) := by
  have tsym : ∀ (cs : List Nat), ∀ r ∈ tableOf cs, r.t = 0 ∨ r.t = 1 := by
    intro cs r hr
    obtain ⟨j, e, rfl⟩ := mem_tableFrom _ 0 r hr
    show (e - 1) % 6 / 3 = 0 ∨ (e - 1) % 6 / 3 = 1
    omega
  refine Transfer.decOn_rename f id hf Primrec.id rfl rfl (tsym es) (tsym _) ?_ h
  intro q s hs
  have hs2 : s < 2 := by omega
  show look (tableOf (act f g es)) (f q) s = (look (tableOf es) q s).map (Transfer.renO f id)
  rw [look_tableOf, look_tableOf, act_getD]
  by_cases hq : q < 4
  · obtain ⟨hfq, hgq⟩ := hfg q hq
    have hlt : 2 * f q + s < 8 := by omega
    have hd : (2 * f q + s) / 2 = f q := by omega
    have hm : (2 * f q + s) % 2 = s := by omega
    rw [if_pos hlt, hd, hm, hgq]
    by_cases he : es.getD (2 * q + s) 0 = 0
    · have e0 : renE f (es.getD (2 * q + s) 0) = 0 := by rw [he]; rfl
      have n1 : ¬ (s < 2 ∧ renE f (es.getD (2 * q + s) 0) ≠ 0) := fun c => c.2 e0
      have n2 : ¬ (s < 2 ∧ es.getD (2 * q + s) 0 ≠ 0) := fun c => c.2 he
      rw [if_neg n1, if_neg n2]
      rfl
    · have hr := renE_ne (f := f) he
      have p1 : s < 2 ∧ renE f (es.getD (2 * q + s) 0) ≠ 0 := ⟨hs2, by rw [hr]; omega⟩
      have p2 : s < 2 ∧ es.getD (2 * q + s) 0 ≠ 0 := ⟨hs2, he⟩
      rw [if_pos p1, if_pos p2, hr]
      have a1 : (1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 + (es.getD (2 * q + s) 0 - 1) % 6 - 1)
          % 6 = (es.getD (2 * q + s) 0 - 1) % 6 := by omega
      have a3 : (1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 + (es.getD (2 * q + s) 0 - 1) % 6 - 1)
          / 6 = f ((es.getD (2 * q + s) 0 - 1) / 6) := by omega
      have a2 : (1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 + (es.getD (2 * q + s) 0 - 1) % 6 - 1)
          % 3 = (es.getD (2 * q + s) 0 - 1) % 3 := by omega
      show some ((1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 + (es.getD (2 * q + s) 0 - 1) % 6 - 1)
            % 6 / 3,
          dnum (dirOf ((1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 +
            (es.getD (2 * q + s) 0 - 1) % 6 - 1) % 3)),
          (1 + f ((es.getD (2 * q + s) 0 - 1) / 6) * 6 + (es.getD (2 * q + s) 0 - 1) % 6 - 1) / 6) =
        some ((es.getD (2 * q + s) 0 - 1) % 6 / 3,
          dnum (dirOf ((es.getD (2 * q + s) 0 - 1) % 3)),
          f ((es.getD (2 * q + s) 0 - 1) / 6))
      rw [a1, a2, a3]
  · have hq4 : 4 ≤ q := Nat.le_of_not_lt hq
    have hf4 := hbig q hq4
    have hge : ¬ (2 * f q + s < 8) := by omega
    have e0 : es.getD (2 * q + s) 0 = 0 := getD_ge es _ (by omega)
    have n1 : ¬ (s < 2 ∧ (if 2 * f q + s < 8 then
        renE f (es.getD (2 * g ((2 * f q + s) / 2) + (2 * f q + s) % 2) 0) else 0) ≠ 0) := by
      rw [if_neg hge]
      exact fun c => c.2 rfl
    have n2 : ¬ (s < 2 ∧ es.getD (2 * q + s) 0 ≠ 0) := fun c => c.2 e0
    rw [if_neg n1, if_neg n2]
    rfl

end URTM.Cover

#print axioms URTM.Cover.decOn_act
#print axioms URTM.Cover.act_comp
