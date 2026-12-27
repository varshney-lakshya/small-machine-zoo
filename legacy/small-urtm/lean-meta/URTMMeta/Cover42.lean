/-
  4 状態 2 記号の覆いの骨組み（葉を仮定に置いた形）。**手書き**。

  仮定 `AllCodes`: 長さ 8・各欄 25 未満の符号 es について、`tableOf es` が可逆なら、その停止は 2 記号の ID の上で判定できる。
  これを仮定すると、決定的・可逆で、出発状態が 4 つ以下、記号が 2 つの表は `IsUTMStrict` の意味で万能でない
  （`no_URTM42_of_allCodes`）。

  鎖: U → `staySrc U`（行き先が出発状態の規則だけ。止まるかどうかは同じ。歩数は同じとは限らない）→ 出発状態を並べた `as` での符号 → 0 を足して長さ 8。
  `AllCodes` は**証明していない**。これを有限の列挙と証明書で示すのが残りの仕事で、このファイルはその受け口。
  範囲: 条件つきの定理 1 本。(4,2) の非存在は主張していない。
-/
import URTMMeta.Code42

namespace URTM.Cover
open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted

/-- 記号数が 2 の表に現れる記号は、空白 0 と、0 でないある 1 つの記号 σ に限られる
    （`MoritaOverSingle.lean` の `Sat.symbols_of_nsyms_two` と同じ証明。あちらは (3,2) の全数検査に依存するので取り込まない）。 -/
theorem symbols_of_nsyms_two' {U : List Quint} (h : Spec.NSyms U = 2) :
    ∃ σ : ℕ, σ ≠ 0 ∧ ∀ a ∈ symbols U, a = 0 ∨ a = σ := by
  have h' : (0 :: symbols U).dedup.length = 2 := h
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp h'
  have hne : x ≠ y := by
    have hnd := List.nodup_dedup (0 :: symbols U)
    rw [hxy] at hnd
    simpa using hnd
  have hmem : ∀ a, a ∈ (0 :: symbols U) → a = x ∨ a = y := fun a ha => by
    have : a ∈ (0 :: symbols U).dedup := List.mem_dedup.mpr ha
    rw [hxy] at this
    simpa using this
  rcases hmem 0 (by simp) with h0 | h0
  · exact ⟨y, fun e => hne (h0.symm.trans e.symm),
      fun a ha => (hmem a (by simp [ha])).imp (fun e => e.trans h0.symm) id⟩
  · exact ⟨x, fun e => hne (e.trans h0),
      fun a ha => (hmem a (by simp [ha])).symm.imp (fun e => e.trans h0.symm) id⟩

/-- `not_isUTMStrict_of_decOn` の `staySrc` 版。 -/
theorem not_isUTMStrict_of_decOn_staySrc {U : List Quint} {σ : Nat} (hdet : Spec.Deterministic U)
    (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) (hdec : DecOn σ (staySrc U)) :
    ¬ Spec.IsUTMStrict U := by
  obtain ⟨f, hf, hfe⟩ := hdec
  apply not_isUTMStrict_of_halting_decidable_on
  refine ⟨f, hf, fun z hz => ?_⟩
  have hbin : Sym2 σ z := by
    intro a ha
    obtain ⟨x, hx⟩ := exists_tape_of_mem ha
    rcases hz.2.2 x with h0 | hs
    · rw [hx] at h0
      exact Or.inl h0
    · rw [hx] at hs
      simp only [symbols] at hs
      obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with h | h
      · exact (sym r hr).1.imp (fun e => h.trans e) (fun e => h.trans e)
      · exact (sym r hr).2.imp (fun e => h.trans e) (fun e => h.trans e)
  rw [halts_iff_staySrc hdet, halts_toID_iff (staySrc_det hdet) 0]
  exact hfe z hbin

theorem tableFrom_zeros : ∀ (m i : Nat), tableFrom i (List.replicate m 0) = []
  | 0, _ => rfl
  | m + 1, i => by
    have ih := tableFrom_zeros m (i + 1)
    simp [List.replicate_succ, tableFrom, ih]

theorem tableFrom_append_zeros (m : Nat) : ∀ (es : List Nat) (i : Nat),
    tableFrom i (es ++ List.replicate m 0) = tableFrom i es
  | [], i => by
    rw [List.nil_append, tableFrom_zeros]
    rfl
  | e :: es, i => by
    have ih := tableFrom_append_zeros m es (i + 1)
    by_cases he : e = 0
    · simp [tableFrom, he, ih]
    · simp [tableFrom, he, ih]

theorem look_some_mem {U : List Quint} {q s : Nat} {o : Nat × Nat × Nat} (h : look U q s = some o) :
    ∃ r ∈ U, r.p = q ∧ r.s = s ∧ o = rhs r := by
  rw [look_eq] at h
  cases hf : find? U q s with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hm, hp, hs⟩ := find?_spec hf
    exact ⟨r, hm, hp, hs, h.symm⟩

theorem mem_listFrom (g : Nat → Nat) : ∀ (n i e : Nat), e ∈ listFrom g n i → ∃ j, e = g j
  | 0, _, _, h => by cases h
  | n + 1, i, e, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨i, h⟩
    · exact mem_listFrom g n (i + 1) e h

theorem length_listFrom (g : Nat → Nat) : ∀ (n i : Nat), (listFrom g n i).length = n
  | 0, _ => rfl
  | n + 1, i => by
    show (listFrom g n (i + 1)).length + 1 = n + 1
    rw [length_listFrom g n (i + 1)]

theorem getD_mem' : ∀ (as : List Nat) (i : Nat), i < as.length → as.getD i 0 ∈ as
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, 0, _ => by
    rw [List.getD_cons_zero]
    exact List.mem_cons_self
  | a :: as, i + 1, h => by
    rw [List.getD_cons_succ]
    exact List.mem_cons_of_mem a (getD_mem' as i (Nat.lt_of_succ_lt_succ h))

theorem idx_getD : ∀ (as : List Nat), as.Nodup → ∀ i, i < as.length → idx as (as.getD i 0) = i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, hnd, 0, _ => by
    rw [List.getD_cons_zero]
    show (if a = a then 0 else idx as a + 1) = 0
    rw [if_pos rfl]
  | a :: as, hnd, i + 1, h => by
    have hi : i < as.length := Nat.lt_of_succ_lt_succ h
    have hn := List.nodup_cons.mp hnd
    have hm := getD_mem' as i hi
    have hne : a ≠ as.getD i 0 := fun e => hn.1 (e ▸ hm)
    rw [List.getD_cons_succ]
    show (if a = as.getD i 0 then 0 else idx as (as.getD i 0) + 1) = i + 1
    rw [if_neg hne, idx_getD as hn.2 i hi]

theorem dirOf_dnum (d : Dir) : dirOf (dnum d) = d := by
  cases d <;> rfl

theorem mem_tableFrom' : ∀ (es : List Nat) (i : Nat) (r : Quint), r ∈ tableFrom i es →
    ∃ j, es.getD j 0 ≠ 0 ∧ r = entQ (i + j) (es.getD j 0)
  | [], _, _, h => by cases h
  | e :: es, i, r, h => by
    have tl : r ∈ tableFrom (i + 1) es →
        ∃ j, (e :: es).getD j 0 ≠ 0 ∧ r = entQ (i + j) ((e :: es).getD j 0) := by
      intro h'
      obtain ⟨j, h1, h2⟩ := mem_tableFrom' es (i + 1) r h'
      have ej : i + 1 + j = i + (j + 1) := by omega
      refine ⟨j + 1, ?_, ?_⟩
      · rw [List.getD_cons_succ]
        exact h1
      · rw [List.getD_cons_succ, ← ej]
        exact h2
    by_cases he : e = 0
    · have e1 : tableFrom i (e :: es) = tableFrom (i + 1) es := by simp [tableFrom, he]
      rw [e1] at h
      exact tl h
    · have e1 : tableFrom i (e :: es) = entQ i e :: tableFrom (i + 1) es := by
        simp [tableFrom, he]
      rw [e1] at h
      rcases List.mem_cons.mp h with h | h
      · refine ⟨0, ?_, ?_⟩
        · rw [List.getD_cons_zero]
          exact he
        · rw [List.getD_cons_zero, Nat.add_zero]
          exact h
      · exact tl h

/-- 状態名と記号を付け替えた規則。 -/
def renQ (as : List Nat) (r : Quint) : Quint := ⟨idx as r.p, bit r.s, bit r.t, r.d, idx as r.q⟩

/-- 符号から作った表の規則は、元の表の規則を付け替えたもの。 -/
theorem mem_tableOf_codeOf {V : List Quint} {σ : Nat} {as : List Nat} (hσ : σ ≠ 0)
    (hnd : as.Nodup) {r' : Quint} (h : r' ∈ tableOf (codeOf V σ as)) :
    ∃ r ∈ V, r' = renQ as r := by
  obtain ⟨j, hne, hr'⟩ := mem_tableFrom' _ 0 r' h
  rw [Nat.zero_add] at hr'
  have hget : (codeOf V σ as).getD j 0 =
      if j < 2 * as.length then encO as (look V (as.getD (j / 2) 0) (symOf σ (j % 2))) else 0 := by
    unfold codeOf
    rw [getD_listFrom]
    simp only [Nat.zero_add]
  rw [hget] at hne hr'
  by_cases hj : j < 2 * as.length
  · rw [if_pos hj] at hne hr'
    cases hl : look V (as.getD (j / 2) 0) (symOf σ (j % 2)) with
    | none =>
      rw [hl] at hne
      exact absurd rfl hne
    | some o =>
      obtain ⟨r, hr, hp, hs, ho⟩ := look_some_mem hl
      rw [hl, ho] at hr'
      have hj2 : j / 2 < as.length := by omega
      refine ⟨r, hr, ?_⟩
      have hd : dnum r.d < 3 := by cases r.d <;> decide
      have hbt := bit_lt r.t
      have hi : idx as r.p = j / 2 := by
        rw [hp]
        exact idx_getD as hnd _ hj2
      have hb : bit r.s = j % 2 := by
        rw [hs]
        unfold symOf bit
        by_cases h0 : j % 2 = 0
        · simp [h0]
        · have h1 : j % 2 = 1 := by omega
          simp [h1, hσ]
      have he : encO as (some (rhs r)) = 1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d := rfl
      rw [he] at hr'
      have a1 : (1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) % 6 / 3 = bit r.t := by omega
      have a2 : (1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) % 3 = dnum r.d := by omega
      have a3 : (1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) / 6 = idx as r.q := by omega
      rw [hr']
      show (⟨j / 2, j % 2, (1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) % 6 / 3,
          dirOf ((1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) % 3),
          (1 + idx as r.q * 6 + bit r.t * 3 + dnum r.d - 1) / 6⟩ : Quint) =
        ⟨idx as r.p, bit r.s, bit r.t, r.d, idx as r.q⟩
      rw [a1, a2, a3, dirOf_dnum, hi, hb]
  · rw [if_neg hj] at hne
    exact absurd rfl hne

/-- 符号から作った表は、元の表が可逆なら可逆（行き先が `as` にあり、書く記号が 0 か σ のとき）。 -/
theorem rev_tableOf_codeOf {V : List Quint} {σ : Nat} {as : List Nat} (hσ : σ ≠ 0)
    (hnd : as.Nodup) (hrev : Spec.Reversible V) (ht : ∀ r ∈ V, r.t = 0 ∨ r.t = σ)
    (hq : ∀ r ∈ V, r.q ∈ as) : Spec.Reversible (tableOf (codeOf V σ as)) := by
  intro r1' h1 r2' h2 hne hqq
  obtain ⟨r1, hr1, e1⟩ := mem_tableOf_codeOf hσ hnd h1
  obtain ⟨r2, hr2, e2⟩ := mem_tableOf_codeOf hσ hnd h2
  subst e1
  subst e2
  have hne' : r1 ≠ r2 := fun e => hne (by rw [e])
  have hidx : idx as r1.q = idx as r2.q := hqq
  have hq' : r1.q = r2.q :=
    (getD_idx as r1.q (hq r1 hr1)).symm.trans
      ((congrArg (fun i => as.getD i 0) hidx).trans (getD_idx as r2.q (hq r2 hr2)))
  obtain ⟨hd, htt⟩ := hrev r1 hr1 r2 hr2 hne' hq'
  refine ⟨hd, ?_⟩
  show bit r1.t ≠ bit r2.t
  intro e
  apply htt
  rcases ht r1 hr1 with a | a <;> rcases ht r2 hr2 with b | b
  · rw [a, b]
  · rw [a, b] at e
    simp [bit, hσ] at e
  · rw [a, b] at e
    simp [bit, hσ] at e
  · rw [a, b]

/-- 列挙の仮定（未証明）: 長さ 8・各欄 25 未満の符号から作った表は、可逆なら 2 記号の ID の上で停止が判定できる。 -/
def AllCodes : Prop :=
  ∀ es : List Nat, es.length = 8 → (∀ e ∈ es, e < 25) → Spec.Reversible (tableOf es) →
    DecOn 1 (tableOf es)

/-- **覆いの骨組み**: `AllCodes` を仮定すると、決定的・可逆で、出発状態が 4 つ以下、記号が 2 つの表は万能でない。 -/
theorem no_URTM42_of_allCodes (H : AllCodes) {U : List Quint} (hdet : Spec.Deterministic U)
    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :
    ¬ Spec.IsUTMStrict U := by
  obtain ⟨σ, hσ, hsym⟩ := symbols_of_nsyms_two' h2
  have sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ) := fun r hr =>
    ⟨hsym r.s (List.mem_flatMap.mpr ⟨r, hr, by simp⟩),
      hsym r.t (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)⟩
  have hnd : ((U.map Quint.p).dedup).Nodup := List.nodup_dedup _
  have hlen : ((U.map Quint.p).dedup).length ≤ 4 := h4
  have hsrc : ∀ r ∈ staySrc U, r.p ∈ (U.map Quint.p).dedup := fun r hr =>
    List.mem_dedup.mpr (List.mem_map.mpr ⟨r, (mem_staySrc.mp hr).1, rfl⟩)
  have htgt : ∀ r ∈ staySrc U, r.q ∈ (U.map Quint.p).dedup := fun r hr =>
    List.mem_dedup.mpr (mem_staySrc.mp hr).2
  have htσ : ∀ r ∈ staySrc U, r.t = 0 ∨ r.t = σ := fun r hr => (sym r (mem_staySrc.mp hr).1).2
  apply not_isUTMStrict_of_decOn_staySrc hdet sym
  apply decOn_of_code hσ hsrc htσ
  have etab : tableOf (codeOf (staySrc U) σ ((U.map Quint.p).dedup) ++
      List.replicate (8 - 2 * ((U.map Quint.p).dedup).length) 0) =
      tableOf (codeOf (staySrc U) σ ((U.map Quint.p).dedup)) :=
    tableFrom_append_zeros _ _ 0
  have key := H (codeOf (staySrc U) σ ((U.map Quint.p).dedup) ++
      List.replicate (8 - 2 * ((U.map Quint.p).dedup).length) 0) ?_ ?_ ?_
  · rw [etab] at key
    exact key
  · rw [List.length_append, List.length_replicate]
    unfold codeOf
    rw [length_listFrom]
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · unfold codeOf at he
      obtain ⟨j, rfl⟩ := mem_listFrom _ _ _ _ he
      cases hl : look (staySrc U) (((U.map Quint.p).dedup).getD (j / 2) 0) (symOf σ (j % 2)) with
      | none => show (0 : Nat) < 25; omega
      | some o =>
        obtain ⟨r, hr, _, _, ho⟩ := look_some_mem hl
        subst ho
        have hi := idx_lt_of_mem _ r.q (htgt r hr)
        have hbt := bit_lt r.t
        have hd : dnum r.d < 3 := by cases r.d <;> decide
        show 1 + idx ((U.map Quint.p).dedup) r.q * 6 + bit r.t * 3 + dnum r.d < 25
        omega
    · rw [List.eq_of_mem_replicate he]
      omega
  · rw [etab]
    exact rev_tableOf_codeOf hσ hnd (staySrc_rev hrev) htσ htgt

end URTM.Cover

#print axioms URTM.Cover.no_URTM42_of_allCodes
