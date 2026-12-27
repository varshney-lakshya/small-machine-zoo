/-
  正規形の符号の列挙（全類の覆いの部品）。**手書き**。

  符号を行（状態ごとの 2 欄）の順に伸ばす。接頭辞 p に行 (a, b) を足す 25 × 25 通りのうち、`okA`・`okB`
  （行の署名が前の行以上、0 でない欄どうしが可逆性の条件に反しない）を満たすものだけを残す。`Good` な符号の
  次の行は必ず残る（`ok_take`）。葉では、与えられた証明書（詰めた表現 `PCert`）を検査する。

    * `Cov Q m p`        : 先頭 m 行が p の `Good` な符号すべてで、Q が成り立つ
    * `CovR Q m p lo hi` : そのうち次の欄が lo 以上 hi 未満のもの
    * `DecE exc es`      : 例外の一覧 exc の符号で停止が判定できるなら、es でも判定できる（葉の Q）
    * `lvlR_sound`     : 1 段の検査 `lvlR` が通れば、下の段の `Cov` から `CovR` が出る
    * `covR_join`・`cov_of_covR`・`covR_of_cov` : 範囲をつなぐ、全範囲から `Cov`、1 欄を 2 欄目で分ける
    * `allCodes_of_cov0`・`no_URTM42_of_cov0` : `Cov (DecE exc) 0 []` と例外の符号での判定可能性から
      `AllCodes`、非万能性

  範囲: 検査器と健全性だけ。証明書のデータは入っていない。全類の検査は**していない**。
  `Cov (DecE exc) 0 []` はどの exc についても**証明していない**。
-/
import URTMMeta.Canon42
import URTMMeta.GPack

namespace URTM.Ghost
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 詰めた証明書からの判定可能性（`no_URTMStrict_pcert` の中身と同じ議論）。 -/
theorem decOn_pcert {U : List Quint} {σ : Nat} {C : PCert} (h : C.Valid σ U) : DecOn σ U := by
  obtain ⟨_, sym, hL, hR, hrule, himm, hst, hdead, htab, hstb⟩ := h
  refine decOn_ghost (Gm := C.gm) hL hR (fun r hr => (sym r hr).2) hrule ?_
    (fun q s l r a b => Nat.min_le_right _ _) ?_
  · intro q s l r a b hs hl hr ha hb hi
    by_cases hq : q < C.qn
    · exact himm q hq s hs l hl r hr a ha b hb hi
    · exfalso
      have e := PCert.ent_zero htab q s l r a b (Nat.le_of_not_lt hq)
      have hi' : (C.ent q s l r a b == 1) = true := hi
      rw [e] at hi'
      exact absurd hi' (by decide)
  · intro q s l r hs hl hr
    refine ⟨C.sa q s, C.sb q s, ?_, ?_, ?_⟩
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).1
      · have e : C.sa q s = 0 := PCert.st_zero hstb q s 0 (Nat.le_of_not_lt hq)
        rw [e]
        exact hL.2.1.1
    · by_cases hq : q < C.qn
      · exact (hst q hq s hs).2
      · have e : C.sb q s = 0 := PCert.st_zero hstb q s 1 (Nat.le_of_not_lt hq)
        rw [e]
        exact hR.2.1.1
    · by_cases hq : q < C.qn
      · exact hdead q hq s hs l hl r hr
      · show (C.ent q s l r (C.sa q s) (C.sb q s) == 2) = false
        rw [PCert.ent_zero htab q s l r _ _ (Nat.le_of_not_lt hq)]
        rfl

end URTM.Ghost

namespace URTM.Cover
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted URTM.Ghost

/-- 2 つの欄が可逆性の条件に反しない（どちらかが空、行き先が違う、または向きが同じで書く記号が違う）。 -/
def pairOK (a b : Nat) : Bool :=
  a == 0 || (b == 0 || ((a - 1) / 6 != (b - 1) / 6 ||
    ((a - 1) % 3 == (b - 1) % 3 && (a - 1) % 6 / 3 != (b - 1) % 6 / 3)))

theorem getD_take : ∀ (es : List Nat) (n i : Nat), i < n → (es.take n).getD i 0 = es.getD i 0
  | [], n, i, _ => by simp
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | e :: es, n + 1, 0, _ => rfl
  | e :: es, n + 1, i + 1, h => by
    rw [List.take_succ_cons, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_take es n i (Nat.lt_of_succ_lt_succ h)

theorem take_two : ∀ (es : List Nat) (n : Nat), n + 2 ≤ es.length →
    es.take (n + 2) = es.take n ++ [es.getD n 0, es.getD (n + 1) 0]
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | _ :: _ :: _, 0, _ => rfl
  | e :: e' :: es, n + 1, h => by
    have h' : n + 2 ≤ (e' :: es).length := by
      have : (e :: e' :: es).length = (e' :: es).length + 1 := rfl
      omega
    have ih := take_two (e' :: es) n h'
    show e :: (e' :: es).take (n + 2) = e :: ((e' :: es).take n ++ _)
    rw [ih]
    rfl

theorem pairOK_intro (a b : Nat)
    (h : a = 0 ∨ b = 0 ∨ (a - 1) / 6 ≠ (b - 1) / 6 ∨
      ((a - 1) % 3 = (b - 1) % 3 ∧ (a - 1) % 6 / 3 ≠ (b - 1) % 6 / 3)) : pairOK a b = true := by
  simpa [pairOK] using h

theorem pairOK_of_rev {es : List Nat} (hrev : Spec.Reversible (tableOf es)) {i j : Nat} (hij : i < j) :
    pairOK (es.getD i 0) (es.getD j 0) = true := by
  apply pairOK_intro
  by_cases ha : es.getD i 0 = 0
  · exact Or.inl ha
  by_cases hb : es.getD j 0 = 0
  · exact Or.inr (Or.inl hb)
  by_cases hq : (es.getD i 0 - 1) / 6 = (es.getD j 0 - 1) / 6
  · have m1 := entQ_mem_tableFrom es 0 i ha
    have m2 := entQ_mem_tableFrom es 0 j hb
    rw [Nat.zero_add] at m1 m2
    have hne : entQ i (es.getD i 0) ≠ entQ j (es.getD j 0) := by
      intro e
      have ep : i / 2 = j / 2 := congrArg Quint.p e
      have es' : i % 2 = j % 2 := congrArg Quint.s e
      omega
    obtain ⟨hd, ht⟩ := hrev _ m1 _ m2 hne hq
    have hd' : dirOf ((es.getD i 0 - 1) % 3) = dirOf ((es.getD j 0 - 1) % 3) := hd
    have ht' : (es.getD i 0 - 1) % 6 / 3 ≠ (es.getD j 0 - 1) % 6 / 3 := ht
    have h3 : (es.getD i 0 - 1) % 3 = (es.getD j 0 - 1) % 3 := by
      have := congrArg dnum hd'
      rw [dnum_dirOf (Nat.mod_lt _ (by omega)), dnum_dirOf (Nat.mod_lt _ (by omega))] at this
      exact this
    exact Or.inr (Or.inr (Or.inr ⟨h3, ht'⟩))
  · exact Or.inr (Or.inr (Or.inl hq))

theorem mem_take_getD : ∀ (es : List Nat) (n x : Nat), x ∈ es.take n → ∃ i, i < n ∧ x = es.getD i 0
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h
  | e :: es, n + 1, x, h => by
    rw [List.take_succ_cons] at h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, Nat.succ_pos n, h⟩
    · obtain ⟨i, hi, e'⟩ := mem_take_getD es n x h
      exact ⟨i + 1, Nat.succ_lt_succ hi, by rw [List.getD_cons_succ]; exact e'⟩

/-- 行の 1 欄目 a が、接頭辞の欄と可逆性の条件に反しない。 -/
def okA (p : List Nat) (a : Nat) : Bool := p.all fun x => pairOK x a

/-- 行 (a, b) を足してよい: 署名が前の行以上、a と b、接頭辞の欄と b が可逆性の条件に反しない。 -/
def okB (p : List Nat) (a b : Nat) : Bool :=
  (decide (p.length < 2) || decide (rowsig p (p.length / 2 - 1) ≤ sigE a * 7 + sigE b)) &&
    (pairOK a b && p.all fun x => pairOK x b)

/-- **`Good` な符号の次の行は刈られない。** -/
theorem ok_take {es : List Nat} (hg : Good es) (m : Nat) (hm : m < 4) :
    okA (es.take (2 * m)) (es.getD (2 * m) 0) = true ∧
      okB (es.take (2 * m)) (es.getD (2 * m) 0) (es.getD (2 * m + 1) 0) = true := by
  obtain ⟨hlen, _, hrev, hs1, hs2, hs3⟩ := hg
  have hl : (es.take (2 * m)).length = 2 * m := by
    rw [List.length_take]
    omega
  have hall : ∀ j, 2 * m ≤ j → ((es.take (2 * m)).all fun x => pairOK x (es.getD j 0)) = true := by
    intro j hj
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_take_getD es _ x hx
    exact pairOK_of_rev hrev (by omega)
  refine ⟨hall _ (Nat.le_refl _), ?_⟩
  unfold okB
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨?_, pairOK_of_rev hrev (Nat.lt_succ_self _), hall _ (Nat.le_succ _)⟩
  rw [hl]
  by_cases h0 : m = 0
  · left
    rw [decide_eq_true_eq]
    omega
  · right
    rw [decide_eq_true_eq]
    have hd : 2 * m / 2 - 1 = m - 1 := by omega
    rw [hd]
    have e1 : rowsig (es.take (2 * m)) (m - 1) = rowsig es (m - 1) := by
      unfold rowsig
      rw [getD_take es _ _ (by omega), getD_take es _ _ (by omega)]
    rw [e1]
    show rowsig es (m - 1) ≤ rowsig es m
    match m, hm, h0 with
    | 1, _, _ => exact hs1
    | 2, _, _ => exact hs2
    | 3, _, _ => exact hs3

/-- 先頭 2m 欄が p の `Good` な符号すべてで、Q が成り立つ。 -/
def Cov (Q : List Nat → Prop) (m : Nat) (p : List Nat) : Prop :=
  ∀ es, Good es → es.take (2 * m) = p → Q es

/-- 先頭 2m 欄が p で、次の欄が lo 以上 hi 未満の `Good` な符号すべてで、Q が成り立つ。 -/
def CovR (Q : List Nat → Prop) (m : Nat) (p : List Nat) (lo hi : Nat) : Prop :=
  ∀ es, Good es → es.take (2 * m) = p → lo ≤ es.getD (2 * m) 0 → es.getD (2 * m) 0 < hi → Q es

/-- 連想リストの検索。 -/
def assoc {β : Type} : List (Nat × β) → Nat → Option β
  | [], _ => none
  | (a, x) :: l, k => if a = k then some x else assoc l k

/-- 1 段の検査（次の欄 a が lo から n 個）: 残る行 (a, b) のすべてに、下の段のデータがあって検査が通る。
    データの鍵は a * 25 + b。 -/
def lvlR {β : Type} (leaf : List Nat → β → Bool) (p : List Nat) (lo n : Nat) (d : List (Nat × β)) :
    Bool :=
  (List.range' lo n).all fun a =>
    !okA p a || (List.range 25).all fun b =>
      !okB p a b || (match assoc d (a * 25 + b) with
        | some x => leaf (p ++ [a, b]) x
        | none => false)

theorem lvlR_sound {Q : List Nat → Prop} {β : Type} {leaf : List Nat → β → Bool} {m : Nat}
    (hm : m < 4) (hleaf : ∀ p' x, leaf p' x = true → Cov Q (m + 1) p') {p : List Nat} {lo n : Nat}
    {d : List (Nat × β)} (h : lvlR leaf p lo n d = true) : CovR Q m p lo (lo + n) := by
  intro es hg htake hlo hhi
  have hlen := hg.1
  have hb := getD_lt25 hg.2.1 (2 * m + 1)
  obtain ⟨oa, ob⟩ := ok_take hg m hm
  rw [htake] at oa ob
  unfold lvlR at h
  rw [List.all_eq_true] at h
  have h1 := h (es.getD (2 * m) 0) (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  rw [oa] at h1
  have h2 : ((List.range 25).all fun b =>
      !okB p (es.getD (2 * m) 0) b || (match assoc d (es.getD (2 * m) 0 * 25 + b) with
        | some x => leaf (p ++ [es.getD (2 * m) 0, b]) x
        | none => false)) = true := by simpa using h1
  rw [List.all_eq_true] at h2
  have h3 := h2 (es.getD (2 * m + 1) 0) (List.mem_range.mpr hb)
  rw [ob] at h3
  have hst : p ++ [es.getD (2 * m) 0, es.getD (2 * m + 1) 0] = es.take (2 * (m + 1)) := by
    have e : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [e, take_two es (2 * m) (by omega), htake]
  rw [hst] at h3
  cases hx : assoc d (es.getD (2 * m) 0 * 25 + es.getD (2 * m + 1) 0) with
  | none =>
    rw [hx] at h3
    simp at h3
  | some x =>
    rw [hx] at h3
    have h4 : leaf (es.take (2 * (m + 1))) x = true := by simpa using h3
    exact hleaf _ x h4 es hg rfl

theorem covR_join {Q : List Nat → Prop} {m : Nat} {p : List Nat} {lo mid hi : Nat}
    (h1 : CovR Q m p lo mid) (h2 : CovR Q m p mid hi) : CovR Q m p lo hi := by
  intro es hg htake hlo hhi
  by_cases h : es.getD (2 * m) 0 < mid
  · exact h1 es hg htake hlo h
  · exact h2 es hg htake (Nat.le_of_not_lt h) hhi

theorem cov_of_covR {Q : List Nat → Prop} {m : Nat} {p : List Nat} (h : CovR Q m p 0 25) :
    Cov Q m p :=
  fun es hg htake => h es hg htake (Nat.zero_le _) (getD_lt25 hg.2.1 _)

/-- 次の欄が a のものを、2 欄目 b ごとの `Cov` に分ける。 -/
theorem covR_of_cov {Q : List Nat → Prop} {m : Nat} (hm : m < 4) {p : List Nat} {a : Nat}
    (h : ∀ b, b < 25 → okA p a = true → okB p a b = true → Cov Q (m + 1) (p ++ [a, b])) :
    CovR Q m p a (a + 1) := by
  intro es hg htake hlo hhi
  have ea : es.getD (2 * m) 0 = a := by omega
  have hlen := hg.1
  obtain ⟨oa, ob⟩ := ok_take hg m hm
  rw [htake, ea] at oa ob
  have hst : p ++ [a, es.getD (2 * m + 1) 0] = es.take (2 * (m + 1)) := by
    have e : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [e, take_two es (2 * m) (by omega), htake, ea]
  exact h _ (getD_lt25 hg.2.1 _) oa ob es hg hst.symm

/-- 例外の一覧 exc の符号で停止が判定できるなら、es でも判定できる。 -/
def DecE (exc : List (List Nat)) (es : List Nat) : Prop :=
  (∀ e ∈ exc, DecOn 1 (tableOf e)) → DecOn 1 (tableOf es)

/-- 葉の検査: 詰めた証明書がその符号の表の証明書になっているか、証明書なしで例外の一覧に載っている。 -/
def leafC (exc : List (List Nat)) (p : List Nat) (C : Option PCert) : Bool :=
  match C with
  | some C => decide (C.Valid 1 (tableOf p))
  | none => decide (p ∈ exc)

/-- 3 行の接頭辞の下の全部。 -/
def chk3 (exc : List (List Nat)) (p : List Nat) (d : List (Nat × Option PCert)) : Bool :=
  lvlR (leafC exc) p 0 25 d
/-- 2 行の接頭辞の下の全部。 -/
def chk2 (exc : List (List Nat)) (p : List Nat) (d : List (Nat × List (Nat × Option PCert))) : Bool :=
  lvlR (chk3 exc) p 0 25 d
/-- 1 行の接頭辞の下の全部。 -/
def chk1 (exc : List (List Nat)) (p : List Nat)
    (d : List (Nat × List (Nat × List (Nat × Option PCert)))) : Bool :=
  lvlR (chk2 exc) p 0 25 d

theorem cov4_of_leaf (exc : List (List Nat)) (p : List Nat) (C : Option PCert)
    (h : leafC exc p C = true) : Cov (DecE exc) 4 p := by
  intro es hg htake hexc
  have e : es = p := by
    rw [← htake, List.take_of_length_le (Nat.le_of_eq hg.1)]
  rw [e]
  cases C with
  | some C => exact decOn_pcert (of_decide_eq_true h)
  | none => exact hexc p (of_decide_eq_true h)

theorem cov3_of_chk3 (exc : List (List Nat)) (p : List Nat) (d : List (Nat × Option PCert))
    (h : chk3 exc p d = true) : Cov (DecE exc) 3 p :=
  cov_of_covR (lvlR_sound (m := 3) (by omega) (cov4_of_leaf exc) h)

theorem cov2_of_chk2 (exc : List (List Nat)) (p : List Nat)
    (d : List (Nat × List (Nat × Option PCert))) (h : chk2 exc p d = true) : Cov (DecE exc) 2 p :=
  cov_of_covR (lvlR_sound (m := 2) (by omega) (cov3_of_chk3 exc) h)

theorem cov1_of_chk1 (exc : List (List Nat)) (p : List Nat)
    (d : List (Nat × List (Nat × List (Nat × Option PCert)))) (h : chk1 exc p d = true) :
    Cov (DecE exc) 1 p :=
  cov_of_covR (lvlR_sound (m := 1) (by omega) (cov2_of_chk2 exc) h)


/-- 範囲つきの断片: 2 行の接頭辞 p の下で、次の欄が lo 以上 lo + n 未満のもの。 -/
theorem covR2_of_lvl (exc : List (List Nat)) (p : List Nat) (lo n : Nat)
    (d : List (Nat × List (Nat × Option PCert))) (h : lvlR (chk3 exc) p lo n d = true) :
    CovR (DecE exc) 2 p lo (lo + n) :=
  lvlR_sound (m := 2) (by omega) (cov3_of_chk3 exc) h

/-- 範囲つきの断片: 1 行の接頭辞 p の下。 -/
theorem covR1_of_lvl (exc : List (List Nat)) (p : List Nat) (lo n : Nat)
    (d : List (Nat × List (Nat × List (Nat × Option PCert)))) (h : lvlR (chk2 exc) p lo n d = true) :
    CovR (DecE exc) 1 p lo (lo + n) :=
  lvlR_sound (m := 1) (by omega) (cov2_of_chk2 exc) h

/-- 範囲つきの断片: 接頭辞なし。 -/
theorem covR0_of_lvl (exc : List (List Nat)) (p : List Nat) (lo n : Nat)
    (d : List (Nat × List (Nat × List (Nat × List (Nat × Option PCert)))))
    (h : lvlR (chk1 exc) p lo n d = true) : CovR (DecE exc) 0 p lo (lo + n) :=
  lvlR_sound (m := 0) (by omega) (cov1_of_chk1 exc) h

/-- 結論を弱めてよい。 -/
theorem cov_mono {Q Q' : List Nat → Prop} (h : ∀ es, Q es → Q' es) {m : Nat} {p : List Nat}
    (H : Cov Q m p) : Cov Q' m p :=
  fun es hg ht => h es (H es hg ht)

theorem covR_mono {Q Q' : List Nat → Prop} (h : ∀ es, Q es → Q' es) {m : Nat} {p : List Nat}
    {lo hi : Nat} (H : CovR Q m p lo hi) : CovR Q' m p lo hi :=
  fun es hg ht h1 h2 => h es (H es hg ht h1 h2)

/-- 例外の一覧は大きくしてよい（断片ごとの一覧を、全体の一覧に持ち上げる）。 -/
theorem decE_mono {e1 e2 : List (List Nat)} (h : ∀ e ∈ e1, e ∈ e2) (es : List Nat)
    (H : DecE e1 es) : DecE e2 es :=
  fun hexc => H (fun e he => hexc e (h e he))

/-- **列挙の出口**: 接頭辞なしの `Cov` が示せれば、例外の一覧の符号での判定可能性から `AllCodes`。 -/
theorem allCodes_of_cov0 {exc : List (List Nat)} (H : Cov (DecE exc) 0 [])
    (hexc : ∀ e ∈ exc, DecOn 1 (tableOf e)) : AllCodes :=
  allCodes_of_good fun es hg => H es hg rfl hexc

/-- **例外つきの非存在**: `Cov (DecE exc) 0 []` が示せれば、例外の一覧の符号で停止が判定できる限り、
    4 状態以下・2 記号の決定的で可逆な表は万能でない。 -/
theorem no_URTM42_of_cov0 {exc : List (List Nat)} (H : Cov (DecE exc) 0 [])
    (hexc : ∀ e ∈ exc, DecOn 1 (tableOf e)) {U : List Quint} (hdet : Spec.Deterministic U)
    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :
    ¬ Spec.IsUTMStrict U :=
  no_URTM42_of_allCodes (allCodes_of_cov0 H hexc) hdet hrev h4 h2

end URTM.Cover

#print axioms URTM.Ghost.decOn_pcert
#print axioms URTM.Cover.ok_take
#print axioms URTM.Cover.lvlR_sound
#print axioms URTM.Cover.covR_of_cov
#print axioms URTM.Cover.cov1_of_chk1
#print axioms URTM.Cover.allCodes_of_cov0
#print axioms URTM.Cover.no_URTM42_of_cov0
#print axioms URTM.Cover.covR0_of_lvl
#print axioms URTM.Cover.decE_mono
